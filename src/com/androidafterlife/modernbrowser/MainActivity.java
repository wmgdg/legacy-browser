package com.androidafterlife.modernbrowser;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.UnsupportedEncodingException;
import java.net.URLEncoder;
import java.util.ArrayList;

import android.app.Activity;
import android.content.ActivityNotFoundException;
import android.content.Intent;
import android.net.Uri;
import android.os.Bundle;
import android.view.KeyEvent;
import android.view.View;
import android.view.inputmethod.EditorInfo;
import android.view.inputmethod.InputMethodManager;
import android.widget.Button;
import android.widget.EditText;
import android.widget.ProgressBar;
import android.widget.TextView;
import android.widget.Toast;

public class MainActivity extends Activity implements BrowserView.Listener {

    private static final String HOME = "https://www.wikipedia.org/";
    private static final String SEARCH = "https://html.duckduckgo.com/html/?q=";

    private BrowserView browser;
    private EditText urlBar;
    private Button backButton, forwardButton, goButton;
    private ProgressBar progress;

    private final ArrayList<String> history = new ArrayList<String>();
    private final ArrayList<Integer> scrolls = new ArrayList<Integer>();
    private int pos = -1;

    @Override
    protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        setContentView(R.layout.activity_main);

        browser = (BrowserView) findViewById(R.id.browser);
        urlBar = (EditText) findViewById(R.id.url_bar);
        backButton = (Button) findViewById(R.id.btn_back);
        forwardButton = (Button) findViewById(R.id.btn_forward);
        goButton = (Button) findViewById(R.id.btn_go);
        progress = (ProgressBar) findViewById(R.id.progress);

        browser.setListener(this);
        try {
            browser.init(readAsset("cacert.pem"));
        } catch (IOException e) {
            Toast.makeText(this, "cacert.pem missing: " + e.getMessage(), Toast.LENGTH_LONG).show();
        }

        backButton.setOnClickListener(new View.OnClickListener() {
            public void onClick(View v) {
                goBack();
            }
        });
        forwardButton.setOnClickListener(new View.OnClickListener() {
            public void onClick(View v) {
                goForward();
            }
        });
        goButton.setOnClickListener(new View.OnClickListener() {
            public void onClick(View v) {
                submitUrlBar();
            }
        });
        urlBar.setOnEditorActionListener(new TextView.OnEditorActionListener() {
            public boolean onEditorAction(TextView v, int actionId, KeyEvent event) {
                if (actionId == EditorInfo.IME_ACTION_GO || actionId == EditorInfo.IME_ACTION_DONE
                        || (event != null && event.getKeyCode() == KeyEvent.KEYCODE_ENTER)) {
                    submitUrlBar();
                    return true;
                }
                return false;
            }
        });
        updateButtons();

        String start = HOME;
        Uri data = getIntent().getData();
        if (data != null) start = data.toString();
        final String first = start;
        // wait until the view has been measured so the layout width is known
        browser.post(new Runnable() {
            public void run() {
                navigate(first);
            }
        });
    }

    private byte[] readAsset(String name) throws IOException {
        InputStream in = getAssets().open(name);
        try {
            ByteArrayOutputStream out = new ByteArrayOutputStream();
            byte[] buf = new byte[16384];
            int n;
            while ((n = in.read(buf)) > 0) out.write(buf, 0, n);
            return out.toByteArray();
        } finally {
            in.close();
        }
    }

    // ---- navigation -------------------------------------------------------------------------

    private String normalize(String input) {
        String s = input.trim();
        if (s.length() == 0) return null;
        String lower = s.toLowerCase();
        if (lower.startsWith("http://") || lower.startsWith("https://")) return s;
        boolean looksLikeHost = s.indexOf(' ') < 0 && (s.indexOf('.') > 0 || lower.startsWith("localhost"));
        if (looksLikeHost) return "https://" + s;
        try {
            return SEARCH + URLEncoder.encode(s, "UTF-8");
        } catch (UnsupportedEncodingException e) {
            return SEARCH + s;
        }
    }

    private void submitUrlBar() {
        String url = normalize(urlBar.getText().toString());
        if (url == null) return;
        InputMethodManager imm = (InputMethodManager) getSystemService(INPUT_METHOD_SERVICE);
        if (imm != null) imm.hideSoftInputFromWindow(urlBar.getWindowToken(), 0);
        browser.requestFocus();
        navigate(url);
    }

    private void navigate(String url) {
        if (pos >= 0) scrolls.set(pos, Integer.valueOf(browser.getScrollPosition()));
        while (history.size() > pos + 1) {
            history.remove(history.size() - 1);
            scrolls.remove(scrolls.size() - 1);
        }
        history.add(url);
        scrolls.add(Integer.valueOf(0));
        pos = history.size() - 1;
        load(url, 0);
    }

    private void load(String url, int scrollY) {
        urlBar.setText(url);
        progress.setProgress(0);
        progress.setVisibility(View.VISIBLE);
        browser.loadUrl(url, scrollY);
        updateButtons();
    }

    private void goBack() {
        if (pos <= 0) return;
        scrolls.set(pos, Integer.valueOf(browser.getScrollPosition()));
        pos--;
        load(history.get(pos), scrolls.get(pos).intValue());
    }

    private void goForward() {
        if (pos < 0 || pos >= history.size() - 1) return;
        scrolls.set(pos, Integer.valueOf(browser.getScrollPosition()));
        pos++;
        load(history.get(pos), scrolls.get(pos).intValue());
    }

    private void updateButtons() {
        backButton.setEnabled(pos > 0);
        forwardButton.setEnabled(pos >= 0 && pos < history.size() - 1);
    }

    @Override
    public boolean onKeyDown(int keyCode, KeyEvent event) {
        if (keyCode == KeyEvent.KEYCODE_BACK && pos > 0) {
            goBack();
            return true;
        }
        return super.onKeyDown(keyCode, event);
    }

    // ---- BrowserView.Listener ---------------------------------------------------------------

    public void onProgress(int percent) {
        progress.setProgress(percent);
        progress.setVisibility(percent >= 100 ? View.GONE : View.VISIBLE);
    }

    public void onPageLoaded(String url, String title) {
        if (pos >= 0 && pos < history.size()) history.set(pos, url); // final URL after redirects
        if (!urlBar.hasFocus()) urlBar.setText(url);
        setTitle(title != null && title.length() > 0 ? title : "Modern Browser");
        updateButtons();
    }

    public void onLinkClicked(String url) {
        String lower = url.toLowerCase();
        if (lower.startsWith("http://") || lower.startsWith("https://")) {
            navigate(url);
            return;
        }
        try {
            startActivity(new Intent(Intent.ACTION_VIEW, Uri.parse(url)));
        } catch (ActivityNotFoundException e) {
            Toast.makeText(this, "Cannot open: " + url, Toast.LENGTH_SHORT).show();
        }
    }

    public void onError(String message) {
        progress.setVisibility(View.GONE);
        Toast.makeText(this, message, Toast.LENGTH_LONG).show();
    }
}
