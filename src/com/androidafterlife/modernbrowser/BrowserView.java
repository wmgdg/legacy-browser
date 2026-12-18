package com.androidafterlife.modernbrowser;

import java.nio.ByteBuffer;
import java.nio.charset.CharacterCodingException;
import java.nio.charset.Charset;
import java.nio.charset.CodingErrorAction;
import java.util.ArrayList;
import java.util.Locale;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.ThreadFactory;

import android.content.Context;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Canvas;
import android.graphics.Color;
import android.graphics.Paint;
import android.graphics.Rect;
import android.graphics.RectF;
import android.graphics.Typeface;
import android.os.Handler;
import android.util.AttributeSet;
import android.util.SparseArray;
import android.view.MotionEvent;
import android.view.VelocityTracker;
import android.view.View;
import android.view.ViewConfiguration;
import android.widget.Scroller;

/**
 * The browser surface. All networking, TLS, HTML parsing and CSS layout happen in
 * libmodernbrowser.so (mbedTLS + litehtml); this class only
 *  - measures / draws text, rectangles and images on request of the native layout engine,
 *  - handles scrolling and taps,
 *  - decodes charsets and bitmaps (things Android already does well).
 */
public class BrowserView extends View {

    static {
        System.loadLibrary("modernbrowser");
    }

    public interface Listener {
        void onProgress(int percent);

        void onPageLoaded(String url, String title);

        void onLinkClicked(String url);

        void onError(String message);
    }

    // ---- native methods -------------------------------------------------------------
    private native String nativeInit(byte[] caPem);

    private native void nativeSetGeneration(int gen);

    private native void nativeLoad(String url, int cssW, int cssH, int gen);

    private native void nativeRelayout(int cssW, int cssH);

    private native boolean nativeDraw(int scrollYCss, int wCss, int hCss);

    private native String nativeClick(int docX, int docY, int clientX, int clientY);

    // ---- state ----------------------------------------------------------------------
    private static final int MAX_BITMAP_BYTES = 12 * 1024 * 1024;

    private static class FontEntry {
        Paint paint;
        int ascent;
    }

    private final Handler ui = new Handler();
    private final ExecutorService worker = Executors.newSingleThreadExecutor(new ThreadFactory() {
        public Thread newThread(Runnable r) {
            // big native stack: TLS handshakes and deeply nested layouts need room
            Thread t = new Thread(null, r, "modernbrowser-worker", 8 * 1024 * 1024);
            t.setDaemon(true);
            return t;
        }
    });

    private Listener listener;
    private final float scale;
    private final int touchSlop;

    private volatile int gen = 0;
    private volatile int runningGen = 0;
    private volatile boolean nativeReady = false;
    private int lastLayoutW = 0;

    private volatile int contentHeightCss = 0;
    private float scrollY = 0;
    private int pendingScroll = 0;

    // used only while native code is drawing (UI thread)
    private Canvas cur;
    private int clipDepth = 0;
    private final Paint fillPaint = new Paint();
    private final Paint ovalPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
    private final Paint imgPaint = new Paint(Paint.FILTER_BITMAP_FLAG);
    private final Rect dstRect = new Rect();
    private final RectF ovalRect = new RectF();

    private final ArrayList<FontEntry> fonts = new ArrayList<FontEntry>();
    private final SparseArray<Bitmap> images = new SparseArray<Bitmap>();
    private int imageBytes = 0;

    private final Scroller scroller;
    private VelocityTracker velocity;
    private float downX, downY, lastY;
    private boolean moved;

    public BrowserView(Context context, AttributeSet attrs) {
        super(context, attrs);
        scale = context.getResources().getDisplayMetrics().density;
        touchSlop = ViewConfiguration.get(context).getScaledTouchSlop();
        scroller = new Scroller(context);
        setBackgroundColor(Color.WHITE);
        setFocusable(true);
    }

    public void setListener(Listener l) {
        listener = l;
    }

    /** Loads the CA bundle into mbedTLS. Must be called once before loadUrl(). */
    public void init(final byte[] caPem) {
        worker.execute(new Runnable() {
            public void run() {
                String err = null;
                try {
                    err = nativeInit(caPem);
                } catch (Throwable t) {
                    err = "native init failed: " + t;
                }
                if (err == null) {
                    nativeReady = true;
                } else {
                    postError(err);
                }
            }
        });
    }

    public void loadUrl(final String url, int restoreScrollY) {
        final int g = ++gen;
        nativeSetGeneration(g); // aborts a running download immediately
        scroller.forceFinished(true);
        scrollY = 0;
        pendingScroll = restoreScrollY;
        final int w = cssWidth();
        final int h = cssHeight();
        lastLayoutW = w;
        worker.execute(new Runnable() {
            public void run() {
                runningGen = g;
                if (!nativeReady) {
                    postError("TLS engine is not ready");
                    return;
                }
                try {
                    nativeLoad(url, w, h, g);
                } catch (Throwable t) {
                    postError("load failed: " + t);
                }
            }
        });
    }

    public void stopLoading() {
        nativeSetGeneration(++gen);
    }

    public int getScrollPosition() {
        return Math.round(scrollY);
    }

    private int cssWidth() {
        int w = getWidth();
        return w <= 0 ? 320 : Math.max(100, Math.round(w / scale));
    }

    private int cssHeight() {
        int h = getHeight();
        return h <= 0 ? 480 : Math.max(100, Math.round(h / scale));
    }

    private void postError(final String msg) {
        ui.post(new Runnable() {
            public void run() {
                if (listener != null) listener.onError(msg);
            }
        });
    }

    private float maxScroll() {
        return Math.max(0f, contentHeightCss * scale - getHeight());
    }

    // ---- callbacks from native (worker thread) -----------------------------------------

    void onNativeProgress(final int percent) {
        if (runningGen != gen) return;
        ui.post(new Runnable() {
            public void run() {
                if (listener != null) listener.onProgress(percent);
            }
        });
    }

    void onNativePageLoaded(final String url, final String title) {
        if (runningGen != gen) return;
        ui.post(new Runnable() {
            public void run() {
                if (listener != null) listener.onPageLoaded(url, title);
            }
        });
    }

    void onNativeLayoutDone(final int heightCss) {
        ui.post(new Runnable() {
            public void run() {
                contentHeightCss = heightCss;
                if (pendingScroll > 0 && maxScroll() >= pendingScroll) {
                    scrollY = pendingScroll;
                    pendingScroll = 0;
                }
                scrollY = Math.min(scrollY, maxScroll());
                invalidate();
            }
        });
    }

    @Override
    protected void onSizeChanged(int w, int h, int oldw, int oldh) {
        super.onSizeChanged(w, h, oldw, oldh);
        int cw = cssWidth();
        if (w > 0 && cw != lastLayoutW) {
            lastLayoutW = cw;
            final int ch = cssHeight();
            worker.execute(new Runnable() {
                public void run() {
                    if (nativeReady) nativeRelayout(lastLayoutW, ch);
                }
            });
        }
    }

    // ---- drawing ------------------------------------------------------------------------

    @Override
    protected void onDraw(Canvas canvas) {
        canvas.drawColor(Color.WHITE);
        if (!nativeReady) return;
        cur = canvas;
        clipDepth = 0;
        canvas.save();
        canvas.scale(scale, scale);
        boolean ok = false;
        try {
            ok = nativeDraw(Math.round(scrollY / scale), cssWidth(), cssHeight() + 1);
        } finally {
            while (clipDepth > 0) {
                canvas.restore();
                clipDepth--;
            }
            canvas.restore();
            cur = null;
        }
        if (!ok) postInvalidateDelayed(100); // layout thread busy: try again shortly
    }

    // Called by native code while nativeDraw() runs --------------------------------------------

    void fillRect(int color, int x, int y, int w, int h) {
        if (cur == null) return;
        fillPaint.setColor(color);
        cur.drawRect(x, y, x + w, y + h, fillPaint);
    }

    void drawOval(int color, int x, int y, int w, int h, boolean fill) {
        if (cur == null) return;
        ovalPaint.setColor(color);
        ovalPaint.setStyle(fill ? Paint.Style.FILL : Paint.Style.STROKE);
        ovalPaint.setStrokeWidth(1f);
        ovalRect.set(x, y, x + w, y + h);
        cur.drawOval(ovalRect, ovalPaint);
    }

    void drawText(int fontId, int color, String text, int x, int y) {
        if (cur == null) return;
        FontEntry f = fontAt(fontId);
        if (f == null) return;
        f.paint.setColor(color);
        cur.drawText(text, x, y + f.ascent, f.paint);
    }

    void drawImage(int id, int x, int y, int w, int h) {
        if (cur == null) return;
        Bitmap bm;
        synchronized (images) {
            bm = images.get(id);
        }
        if (bm == null || bm.isRecycled()) return;
        dstRect.set(x, y, x + w, y + h);
        cur.drawBitmap(bm, null, dstRect, imgPaint);
    }

    void clipRect(int x, int y, int w, int h) {
        if (cur == null) return;
        cur.save();
        cur.clipRect(x, y, x + w, y + h);
        clipDepth++;
    }

    void restoreClip() {
        if (cur == null || clipDepth <= 0) return;
        cur.restore();
        clipDepth--;
    }

    // Called by native layout (worker thread, native lock held) ----------------------------------

    private FontEntry fontAt(int id) {
        synchronized (fonts) {
            return (id >= 0 && id < fonts.size()) ? fonts.get(id) : null;
        }
    }

    /** returns {id, height, ascent, descent, xHeight} */
    int[] createFont(String face, int size, int weight, boolean italic, int decoration) {
        String f = face == null ? "" : face.toLowerCase(Locale.US);
        Typeface base;
        if (f.indexOf("mono") >= 0 || f.indexOf("courier") >= 0 || f.indexOf("consolas") >= 0) {
            base = Typeface.MONOSPACE;
        } else if (f.indexOf("sans") >= 0) {
            base = Typeface.SANS_SERIF;
        } else if (f.indexOf("serif") >= 0 || f.indexOf("times") >= 0 || f.indexOf("georgia") >= 0
                || f.indexOf("mincho") >= 0) {
            base = Typeface.SERIF;
        } else {
            base = Typeface.SANS_SERIF;
        }
        int style = Typeface.NORMAL;
        if (weight >= 600 && italic) style = Typeface.BOLD_ITALIC;
        else if (weight >= 600) style = Typeface.BOLD;
        else if (italic) style = Typeface.ITALIC;

        Paint p = new Paint(Paint.ANTI_ALIAS_FLAG | Paint.SUBPIXEL_TEXT_FLAG);
        p.setTypeface(Typeface.create(base, style));
        p.setTextSize(Math.max(1, size));
        if ((decoration & 1) != 0) p.setUnderlineText(true);
        if ((decoration & 2) != 0) p.setStrikeThruText(true);

        Paint.FontMetrics fm = p.getFontMetrics();
        FontEntry e = new FontEntry();
        e.paint = p;
        e.ascent = Math.round(-fm.ascent);
        int descent = Math.round(fm.descent);
        Rect b = new Rect();
        p.getTextBounds("x", 0, 1, b);
        int xh = Math.max(1, b.height());
        int id;
        synchronized (fonts) {
            fonts.add(e);
            id = fonts.size() - 1;
        }
        return new int[] { id, e.ascent + descent, e.ascent, descent, xh };
    }

    void deleteFont(int id) {
        synchronized (fonts) {
            if (id >= 0 && id < fonts.size()) fonts.set(id, null);
        }
    }

    int measureText(int fontId, String text) {
        FontEntry f = fontAt(fontId);
        if (f == null) return 0;
        return (int) Math.ceil(f.paint.measureText(text));
    }

    /** Decodes an image and keeps it for drawing. Returns {width, height} of the original or null. */
    int[] decodeImage(byte[] data, int id) {
        try {
            BitmapFactory.Options o = new BitmapFactory.Options();
            o.inJustDecodeBounds = true;
            BitmapFactory.decodeByteArray(data, 0, data.length, o);
            int w = o.outWidth, h = o.outHeight;
            if (w <= 0 || h <= 0) return null;
            boolean alpha = data.length > 3 && ((data[0] & 0xFF) == 0x89 || data[0] == 'G');
            int sample = 1;
            while (w / sample > 1280 || h / sample > 1280) sample *= 2;
            int bpp = alpha ? 4 : 2;
            while ((long) (w / sample) * (h / sample) * bpp > 4L * 1024 * 1024) sample *= 2;
            if (imageBytes + (w / sample) * (h / sample) * bpp > MAX_BITMAP_BYTES) return null;
            BitmapFactory.Options d = new BitmapFactory.Options();
            d.inSampleSize = sample;
            d.inPreferredConfig = alpha ? Bitmap.Config.ARGB_8888 : Bitmap.Config.RGB_565;
            Bitmap bm = BitmapFactory.decodeByteArray(data, 0, data.length, d);
            if (bm == null) return null;
            synchronized (images) {
                images.put(id, bm);
                imageBytes += bm.getRowBytes() * bm.getHeight();
            }
            return new int[] { w, h };
        } catch (OutOfMemoryError e) {
            return null;
        } catch (RuntimeException e) {
            return null;
        }
    }

    void clearImages() {
        synchronized (images) {
            for (int i = 0; i < images.size(); i++) {
                Bitmap b = images.valueAt(i);
                if (b != null) b.recycle();
            }
            images.clear();
            imageBytes = 0;
        }
    }

    /** Converts the downloaded bytes to UTF-8 (HTTP header, BOM, then <meta charset> sniffing). */
    byte[] decodeBody(byte[] data, String contentType) {
        try {
            String cs = extractCharset(contentType);
            if (data.length >= 3 && (data[0] & 0xFF) == 0xEF && (data[1] & 0xFF) == 0xBB && (data[2] & 0xFF) == 0xBF) {
                return data;
            }
            if (cs == null || !supported(cs)) {
                String head = new String(data, 0, Math.min(data.length, 4096), "ISO-8859-1").toLowerCase(Locale.US);
                int i = head.indexOf("charset=");
                cs = null;
                if (i >= 0) {
                    int s = i + 8;
                    while (s < head.length() && (head.charAt(s) == '"' || head.charAt(s) == '\'' || head.charAt(s) == ' ')) s++;
                    int e = s;
                    while (e < head.length() && "\"' ;>/\r\n".indexOf(head.charAt(e)) < 0) e++;
                    cs = head.substring(s, e);
                }
            }
            if (cs != null && supported(cs)) {
                String n = cs.toLowerCase(Locale.US);
                if (n.equals("utf-8") || n.equals("utf8")) return data;
                return new String(data, cs).getBytes("UTF-8");
            }
            try {
                Charset.forName("UTF-8").newDecoder().onMalformedInput(CodingErrorAction.REPORT)
                        .onUnmappableCharacter(CodingErrorAction.REPORT).decode(ByteBuffer.wrap(data));
                return data; // valid UTF-8
            } catch (CharacterCodingException e) {
                String fallback = "ja".equals(Locale.getDefault().getLanguage()) && supported("Shift_JIS")
                        ? "Shift_JIS" : "windows-1252";
                return new String(data, fallback).getBytes("UTF-8");
            }
        } catch (Exception e) {
            return data;
        }
    }

    private static String extractCharset(String ct) {
        if (ct == null) return null;
        int i = ct.toLowerCase(Locale.US).indexOf("charset=");
        if (i < 0) return null;
        String s = ct.substring(i + 8).trim();
        int e = 0;
        while (e < s.length() && ";\"' ".indexOf(s.charAt(e)) < 0) e++;
        return s.substring(0, e);
    }

    private static boolean supported(String cs) {
        try {
            return cs.length() > 0 && Charset.isSupported(cs);
        } catch (RuntimeException e) {
            return false;
        }
    }

    // ---- touch: drag to scroll, tap to follow links ---------------------------------------------

    @Override
    public boolean onTouchEvent(MotionEvent ev) {
        if (velocity == null) velocity = VelocityTracker.obtain();
        velocity.addMovement(ev);
        float y = ev.getY();
        switch (ev.getAction() & MotionEvent.ACTION_MASK) {
            case MotionEvent.ACTION_DOWN:
                scroller.forceFinished(true);
                downX = ev.getX();
                downY = y;
                lastY = y;
                moved = false;
                return true;
            case MotionEvent.ACTION_MOVE:
                if (!moved && Math.abs(y - downY) > touchSlop) moved = true;
                if (moved) {
                    pendingScroll = 0;
                    scrollY = Math.max(0f, Math.min(maxScroll(), scrollY + (lastY - y)));
                    lastY = y;
                    invalidate();
                }
                return true;
            case MotionEvent.ACTION_UP:
                if (!moved) {
                    tap(ev.getX(), y);
                } else {
                    velocity.computeCurrentVelocity(1000);
                    int vy = (int) -velocity.getYVelocity();
                    scroller.fling(0, Math.round(scrollY), 0, vy, 0, 0, 0, Math.round(maxScroll()));
                    invalidate();
                }
                recycleVelocity();
                return true;
            case MotionEvent.ACTION_CANCEL:
                recycleVelocity();
                return true;
            default:
                return true;
        }
    }

    private void recycleVelocity() {
        if (velocity != null) {
            velocity.recycle();
            velocity = null;
        }
    }

    private void tap(float x, float y) {
        if (!nativeReady) return;
        int cx = Math.round(x / scale);
        int cy = Math.round(y / scale);
        int doc = cy + Math.round(scrollY / scale);
        String link = nativeClick(cx, doc, cx, cy);
        if (link != null && listener != null) listener.onLinkClicked(link);
    }

    @Override
    public void computeScroll() {
        if (scroller.computeScrollOffset()) {
            scrollY = Math.max(0f, Math.min(maxScroll(), scroller.getCurrY()));
            postInvalidate();
        }
    }
}
