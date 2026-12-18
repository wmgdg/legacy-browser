// native_browser.cpp
//
// Modern Browser for Android 2.3 (API 10 / armeabi-v7a)
//
//  * HTTP/1.1 client written on top of mbedTLS 3.6 (TLS 1.2 / 1.3, SNI,
//    certificate verification against the bundled Mozilla cacert.pem)
//    - chunked transfer, gzip/deflate (zlib), redirects, keep-alive, cookies
//  * litehtml (HTML5 + CSS3 layout) drives a document_container that forwards
//    text measuring / drawing to the Java side (android.graphics.Canvas)
//
// All JNI entry points belong to com.androidafterlife.modernbrowser.BrowserView.

#include <jni.h>
#include <android/log.h>

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <functional>
#include <map>
#include <mutex>
#include <string>
#include <unordered_map>
#include <vector>

#include <arpa/inet.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <signal.h>
#include <sys/select.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/types.h>
#include <unistd.h>

#include <zlib.h>

#include "mbedtls/ctr_drbg.h"
#include "mbedtls/entropy.h"
#include "mbedtls/error.h"
#include "mbedtls/net_sockets.h"
#include "mbedtls/ssl.h"
#include "mbedtls/x509_crt.h"
#include "psa/crypto.h"

#include <litehtml.h>

#define TAG "ModernBrowser"
#define LOGI(...) __android_log_print(ANDROID_LOG_INFO, TAG, __VA_ARGS__)
#define LOGE(...) __android_log_print(ANDROID_LOG_ERROR, TAG, __VA_ARGS__)

// If the device clock is before this date it is clearly wrong (old devices
// often reset to 2010/2011); certificate validity *dates* are then ignored.
#define NB_MIN_VALID_EPOCH 1735689600L /* 2025-01-01 */

static const char* const kUserAgent =
    "Mozilla/5.0 (Linux; U; Android 2.3.5; ja-jp) AppleWebKit/533.1 "
    "(KHTML, like Gecko) Version/4.0 Mobile Safari/533.1 ModernBrowser/1.0";

// Lowest-priority defaults so that form controls get a visible size (litehtml draws them as empty boxes).
static const char* const kFormCss =
    "input{display:inline-block;width:12em;height:1.5em;border:1px solid #888;background:#fff;padding:2px;margin:2px;vertical-align:middle}"
    "input[type=checkbox],input[type=radio]{width:14px;height:14px;padding:0}"
    "input[type=hidden]{display:none}"
    "input[type=submit],input[type=button],input[type=reset]{width:auto;min-width:5em;background:#ddd}"
    "button{display:inline-block;padding:3px 8px;background:#ddd;border:1px solid #888;margin:2px}"
    "textarea{display:block;width:90%;height:6em;border:1px solid #888;background:#fff;padding:2px;margin:2px}"
    "select{display:inline-block;min-width:6em;height:1.5em;border:1px solid #888;background:#fff;margin:2px}";

static const char* const kUserCss =
    "img{max-width:100%}"
    "pre{white-space:pre-wrap;word-wrap:break-word}";

// ============================================================================
//  Generic helpers
// ============================================================================

static std::atomic<int> g_cur_gen(0);   // generation requested by the UI
static std::atomic<int> g_task_gen(0);  // generation of the running load
static inline bool cancelled() { return g_cur_gen.load() != g_task_gen.load(); }

static long long now_ms() {
  struct timeval tv;
  gettimeofday(&tv, NULL);
  return (long long)tv.tv_sec * 1000LL + tv.tv_usec / 1000;
}

static std::string lower(std::string s) {
  for (size_t i = 0; i < s.size(); ++i)
    if (s[i] >= 'A' && s[i] <= 'Z') s[i] = (char)(s[i] + 32);
  return s;
}

static std::string trim(const std::string& s) {
  size_t a = 0, b = s.size();
  while (a < b && (unsigned char)s[a] <= ' ') ++a;
  while (b > a && (unsigned char)s[b - 1] <= ' ') --b;
  return s.substr(a, b - a);
}

static bool starts_with(const std::string& s, const char* p) {
  return s.compare(0, strlen(p), p) == 0;
}

static std::string html_escape(const std::string& in) {
  std::string o;
  for (size_t i = 0; i < in.size(); ++i) {
    switch (in[i]) {
      case '&': o += "&amp;"; break;
      case '<': o += "&lt;"; break;
      case '>': o += "&gt;"; break;
      case '"': o += "&quot;"; break;
      default: o += in[i];
    }
  }
  return o;
}

// ----- UTF-8 <-> UTF-16 (JNI NewStringUTF cannot handle 4-byte sequences) ----

static void utf8_to_utf16(const char* s, std::vector<jchar>& out) {
  const unsigned char* p = (const unsigned char*)s;
  out.clear();
  while (*p) {
    unsigned cp;
    int n;
    if (*p < 0x80) { cp = *p; n = 1; }
    else if ((*p & 0xE0) == 0xC0) { cp = *p & 0x1F; n = 2; }
    else if ((*p & 0xF0) == 0xE0) { cp = *p & 0x0F; n = 3; }
    else if ((*p & 0xF8) == 0xF0) { cp = *p & 0x07; n = 4; }
    else { out.push_back(0xFFFD); ++p; continue; }
    int i = 1;
    for (; i < n; ++i) {
      if ((p[i] & 0xC0) != 0x80) break;
      cp = (cp << 6) | (p[i] & 0x3F);
    }
    if (i < n) { out.push_back(0xFFFD); p += i; continue; }
    p += n;
    if (cp >= 0x10000 && cp <= 0x10FFFF) {
      cp -= 0x10000;
      out.push_back((jchar)(0xD800 + (cp >> 10)));
      out.push_back((jchar)(0xDC00 + (cp & 0x3FF)));
    } else if (cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) {
      out.push_back(0xFFFD);
    } else {
      out.push_back((jchar)cp);
    }
  }
}

static jstring new_jstring(JNIEnv* e, const char* utf8) {
  std::vector<jchar> v;
  utf8_to_utf16(utf8 ? utf8 : "", v);
  return e->NewString(v.empty() ? (const jchar*)"" : &v[0], (jsize)v.size());
}

static std::string jstring_to_utf8(JNIEnv* e, jstring s) {
  std::string out;
  if (!s) return out;
  const jchar* c = e->GetStringChars(s, NULL);
  jsize n = e->GetStringLength(s);
  for (jsize i = 0; i < n; ++i) {
    unsigned cp = c[i];
    if (cp >= 0xD800 && cp <= 0xDBFF && i + 1 < n && c[i + 1] >= 0xDC00 && c[i + 1] <= 0xDFFF) {
      cp = 0x10000 + ((cp - 0xD800) << 10) + (c[i + 1] - 0xDC00);
      ++i;
    }
    if (cp < 0x80) out += (char)cp;
    else if (cp < 0x800) { out += (char)(0xC0 | (cp >> 6)); out += (char)(0x80 | (cp & 0x3F)); }
    else if (cp < 0x10000) {
      out += (char)(0xE0 | (cp >> 12));
      out += (char)(0x80 | ((cp >> 6) & 0x3F));
      out += (char)(0x80 | (cp & 0x3F));
    } else {
      out += (char)(0xF0 | (cp >> 18));
      out += (char)(0x80 | ((cp >> 12) & 0x3F));
      out += (char)(0x80 | ((cp >> 6) & 0x3F));
      out += (char)(0x80 | (cp & 0x3F));
    }
  }
  e->ReleaseStringChars(s, c);
  return out;
}

// ============================================================================
//  URLs
// ============================================================================

struct Url {
  std::string scheme, host, hostheader, path;  // path includes the query
  int port;
  bool tls;
  Url() : port(80), tls(false) {}
};

static std::string encode_path(const std::string& in) {
  static const char* hex = "0123456789ABCDEF";
  std::string o;
  for (size_t i = 0; i < in.size(); ++i) {
    unsigned char c = (unsigned char)in[i];
    if (c <= 0x20 || c >= 0x7F || c == '"' || c == '<' || c == '>' || c == '\\' ||
        c == '^' || c == '`' || c == '{' || c == '|' || c == '}') {
      o += '%';
      o += hex[c >> 4];
      o += hex[c & 15];
    } else {
      o += (char)c;
    }
  }
  return o;
}

static bool parse_url(const std::string& s, Url& u) {
  size_t p = s.find("://");
  if (p == std::string::npos) return false;
  u.scheme = lower(s.substr(0, p));
  if (u.scheme == "http") { u.tls = false; u.port = 80; }
  else if (u.scheme == "https") { u.tls = true; u.port = 443; }
  else return false;
  size_t a = p + 3;
  size_t e = s.find_first_of("/?#", a);
  std::string auth = s.substr(a, e == std::string::npos ? std::string::npos : e - a);
  std::string rest = (e == std::string::npos) ? std::string() : s.substr(e);
  size_t h = rest.find('#');
  if (h != std::string::npos) rest.erase(h);
  if (rest.empty() || rest[0] == '?') rest = "/" + rest;
  size_t at = auth.rfind('@');
  if (at != std::string::npos) auth.erase(0, at + 1);
  std::string portstr;
  bool v6 = false;
  if (!auth.empty() && auth[0] == '[') {
    size_t c = auth.find(']');
    if (c == std::string::npos) return false;
    u.host = auth.substr(1, c - 1);
    v6 = true;
    if (c + 1 < auth.size() && auth[c + 1] == ':') portstr = auth.substr(c + 2);
  } else {
    size_t c = auth.rfind(':');
    if (c != std::string::npos) { u.host = auth.substr(0, c); portstr = auth.substr(c + 1); }
    else u.host = auth;
  }
  if (u.host.empty()) return false;
  int defport = u.port;
  if (!portstr.empty()) {
    int pn = atoi(portstr.c_str());
    if (pn <= 0 || pn > 65535) return false;
    u.port = pn;
  }
  u.hostheader = v6 ? "[" + u.host + "]" : u.host;
  if (u.port != defport) {
    char b[16];
    snprintf(b, sizeof b, ":%d", u.port);
    u.hostheader += b;
  }
  u.path = encode_path(rest);
  return true;
}

static bool has_scheme(const std::string& r) {
  for (size_t i = 0; i < r.size(); ++i) {
    char c = r[i];
    if (c == ':') return i > 0;
    bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
              (i > 0 && ((c >= '0' && c <= '9') || c == '+' || c == '-' || c == '.'));
    if (!ok) return false;
  }
  return false;
}

// Remove "." and ".." segments. `p` may carry a "?query" tail.
static std::string normalize_path(const std::string& p) {
  size_t t = p.find_first_of("?#");
  std::string path = p.substr(0, t);
  std::string tail = (t == std::string::npos) ? std::string() : p.substr(t);
  std::vector<std::string> segs;
  size_t i = 0;
  bool trailing = false;
  while (i <= path.size()) {
    size_t j = path.find('/', i);
    if (j == std::string::npos) j = path.size();
    std::string seg = path.substr(i, j - i);
    trailing = false;
    if (seg == "..") { if (!segs.empty()) segs.pop_back(); trailing = true; }
    else if (seg == ".") { trailing = true; }
    else if (!seg.empty()) segs.push_back(seg);
    else if (j == path.size()) trailing = true;
    if (j == path.size()) break;
    i = j + 1;
  }
  std::string out;
  for (size_t k = 0; k < segs.size(); ++k) out += "/" + segs[k];
  if (out.empty() || trailing) out += "/";
  return out + tail;
}

static std::string resolve_url(const std::string& base, const std::string& refIn) {
  std::string ref = trim(refIn);
  if (ref.empty()) return base;
  if (has_scheme(ref)) return ref;
  size_t p = base.find("://");
  if (p == std::string::npos) return ref;
  std::string scheme = base.substr(0, p);
  size_t hostEnd = base.find_first_of("/?#", p + 3);
  std::string origin = base.substr(0, hostEnd == std::string::npos ? base.size() : hostEnd);
  if (ref.compare(0, 2, "//") == 0) return scheme + ":" + ref;
  std::string bpath = (hostEnd == std::string::npos) ? std::string("/") : base.substr(hostEnd);
  size_t fr = bpath.find('#');
  if (fr != std::string::npos) bpath.erase(fr);
  if (bpath.empty() || bpath[0] == '?') bpath = "/" + bpath;
  if (ref[0] == '#') return origin + bpath + ref;
  if (ref[0] == '?') return origin + bpath.substr(0, bpath.find('?')) + ref;
  if (ref[0] == '/') return origin + normalize_path(ref);
  std::string pathonly = bpath.substr(0, bpath.find('?'));
  std::string dir = pathonly.substr(0, pathonly.rfind('/') + 1);
  return origin + normalize_path(dir + ref);
}

// ============================================================================
//  Cookies (in memory, per process)
// ============================================================================

struct Cookie {
  std::string name, value, domain, path;
  bool secure, host_only;
  Cookie() : secure(false), host_only(true) {}
};
static std::vector<Cookie> g_cookies;

static void cookie_remove(const std::string& name, const std::string& domain, const std::string& path) {
  for (size_t i = 0; i < g_cookies.size(); ++i) {
    if (g_cookies[i].name == name && g_cookies[i].domain == domain && g_cookies[i].path == path) {
      g_cookies.erase(g_cookies.begin() + i);
      return;
    }
  }
}

static bool cookie_expired_by_date(const std::string& v) {
  // look for a 4 digit year inside an Expires value
  for (size_t i = 0; i + 4 <= v.size(); ++i) {
    if (isdigit((unsigned char)v[i]) && isdigit((unsigned char)v[i + 1]) &&
        isdigit((unsigned char)v[i + 2]) && isdigit((unsigned char)v[i + 3]) &&
        (i == 0 || !isdigit((unsigned char)v[i - 1])) &&
        (i + 4 == v.size() || !isdigit((unsigned char)v[i + 4]))) {
      int year = atoi(v.substr(i, 4).c_str());
      time_t t = time(NULL);
      struct tm tmv;
      gmtime_r(&t, &tmv);
      return year < tmv.tm_year + 1900;
    }
  }
  return false;
}

static void cookie_store(const std::string& host, const std::string& reqpath, const std::string& header) {
  std::vector<std::string> parts;
  size_t i = 0;
  while (i <= header.size()) {
    size_t j = header.find(';', i);
    if (j == std::string::npos) j = header.size();
    parts.push_back(trim(header.substr(i, j - i)));
    i = j + 1;
  }
  if (parts.empty()) return;
  size_t eq = parts[0].find('=');
  if (eq == std::string::npos || eq == 0) return;
  Cookie c;
  c.name = parts[0].substr(0, eq);
  c.value = parts[0].substr(eq + 1);
  c.domain = lower(host);
  std::string dpath = reqpath.substr(0, reqpath.find('?'));
  dpath = dpath.substr(0, dpath.rfind('/') + 1);
  c.path = dpath.empty() ? "/" : dpath;
  bool remove = false;
  for (size_t k = 1; k < parts.size(); ++k) {
    size_t e2 = parts[k].find('=');
    std::string an = lower(trim(parts[k].substr(0, e2)));
    std::string av = (e2 == std::string::npos) ? std::string() : trim(parts[k].substr(e2 + 1));
    if (an == "domain" && !av.empty()) {
      if (av[0] == '.') av.erase(0, 1);
      av = lower(av);
      if (host == av || (host.size() > av.size() && host.compare(host.size() - av.size() - 1, std::string::npos, "." + av) == 0)) {
        c.domain = av;
        c.host_only = false;
      }
    } else if (an == "path" && !av.empty() && av[0] == '/') {
      c.path = av;
    } else if (an == "secure") {
      c.secure = true;
    } else if (an == "max-age") {
      if (atol(av.c_str()) <= 0) remove = true;
    } else if (an == "expires") {
      if (cookie_expired_by_date(av)) remove = true;
    }
  }
  cookie_remove(c.name, c.domain, c.path);
  if (!remove && g_cookies.size() < 400) g_cookies.push_back(c);
}

static std::string cookie_header(const std::string& host, const std::string& path, bool secure) {
  std::string h = lower(host), out;
  std::string pth = path.substr(0, path.find('?'));
  for (size_t i = 0; i < g_cookies.size(); ++i) {
    const Cookie& c = g_cookies[i];
    if (c.secure && !secure) continue;
    bool dm = (h == c.domain) ||
              (!c.host_only && h.size() > c.domain.size() &&
               h.compare(h.size() - c.domain.size() - 1, std::string::npos, "." + c.domain) == 0);
    if (!dm) continue;
    if (pth.compare(0, c.path.size(), c.path) != 0) continue;
    if (!out.empty()) out += "; ";
    out += c.name + "=" + c.value;
  }
  return out;
}

// ============================================================================
//  TLS / socket connection
// ============================================================================

static mbedtls_entropy_context g_entropy;
static mbedtls_ctr_drbg_context g_drbg;
static mbedtls_x509_crt g_ca;
static mbedtls_ssl_config g_conf;
static bool g_tls_ready = false;

struct Conn {
  bool open, tls, ssl_inited;
  std::string host;
  int port;
  mbedtls_net_context net;
  mbedtls_ssl_context ssl;
  Conn() : open(false), tls(false), ssl_inited(false), port(0) { mbedtls_net_init(&net); }
};
static Conn g_conn;

static std::string mbed_err(int ret) {
  char buf[200];
  mbedtls_strerror(ret, buf, sizeof buf);
  char out[260];
  snprintf(out, sizeof out, "%s (-0x%04X)", buf, (unsigned)(-ret));
  return out;
}

static std::string tls_init(const unsigned char* pem, size_t len) {
  signal(SIGPIPE, SIG_IGN);
  if (psa_crypto_init() != PSA_SUCCESS) return "psa_crypto_init failed";
  mbedtls_entropy_init(&g_entropy);
  mbedtls_ctr_drbg_init(&g_drbg);
  int ret = mbedtls_ctr_drbg_seed(&g_drbg, mbedtls_entropy_func, &g_entropy,
                                  (const unsigned char*)"modernbrowser", 13);
  if (ret != 0) return "ctr_drbg_seed: " + mbed_err(ret);
  mbedtls_x509_crt_init(&g_ca);
  std::string buf((const char*)pem, len);  // std::string guarantees a trailing NUL
  ret = mbedtls_x509_crt_parse(&g_ca, (const unsigned char*)buf.c_str(), buf.size() + 1);
  if (ret < 0) return "cacert.pem: " + mbed_err(ret);
  LOGI("CA bundle loaded (%d certificates skipped)", ret);
  mbedtls_ssl_config_init(&g_conf);
  ret = mbedtls_ssl_config_defaults(&g_conf, MBEDTLS_SSL_IS_CLIENT, MBEDTLS_SSL_TRANSPORT_STREAM,
                                    MBEDTLS_SSL_PRESET_DEFAULT);
  if (ret != 0) return "ssl_config_defaults: " + mbed_err(ret);
  mbedtls_ssl_conf_authmode(&g_conf, MBEDTLS_SSL_VERIFY_OPTIONAL);  // checked manually below
  mbedtls_ssl_conf_ca_chain(&g_conf, &g_ca, NULL);
  mbedtls_ssl_conf_rng(&g_conf, mbedtls_ctr_drbg_random, &g_drbg);
  mbedtls_ssl_conf_min_tls_version(&g_conf, MBEDTLS_SSL_VERSION_TLS1_2);
  mbedtls_ssl_conf_read_timeout(&g_conf, 1000);
  g_tls_ready = true;
  return "";
}

static void conn_close(Conn& c) {
  if (c.ssl_inited) { mbedtls_ssl_free(&c.ssl); c.ssl_inited = false; }
  if (c.open) { mbedtls_net_free(&c.net); c.open = false; }
}

static bool tcp_connect(const std::string& host, int port, int& fdOut, std::string& err) {
  struct addrinfo hints, *res = NULL;
  memset(&hints, 0, sizeof hints);
  hints.ai_family = AF_UNSPEC;
  hints.ai_socktype = SOCK_STREAM;
  char ps[16];
  snprintf(ps, sizeof ps, "%d", port);
  int gr = getaddrinfo(host.c_str(), ps, &hints, &res);
  if (gr != 0 || !res) { err = "DNS lookup failed: " + host; return false; }
  bool ok = false;
  for (struct addrinfo* ai = res; ai && !ok; ai = ai->ai_next) {
    if (cancelled()) { err = "cancelled"; break; }
    int fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
    if (fd < 0) continue;
    int fl = fcntl(fd, F_GETFL, 0);
    fcntl(fd, F_SETFL, fl | O_NONBLOCK);
    int r = connect(fd, ai->ai_addr, ai->ai_addrlen);
    if (r < 0 && errno == EINPROGRESS) {
      long long deadline = now_ms() + 12000;
      for (;;) {
        if (cancelled() || now_ms() > deadline) { r = -1; errno = ETIMEDOUT; break; }
        fd_set wf;
        FD_ZERO(&wf);
        FD_SET(fd, &wf);
        struct timeval tv;
        tv.tv_sec = 0;
        tv.tv_usec = 200000;
        int s = select(fd + 1, NULL, &wf, NULL, &tv);
        if (s > 0) {
          int soerr = 0;
          socklen_t sl = sizeof soerr;
          getsockopt(fd, SOL_SOCKET, SO_ERROR, &soerr, &sl);
          if (soerr == 0) r = 0; else { r = -1; errno = soerr; }
          break;
        }
        if (s < 0 && errno != EINTR) { r = -1; break; }
      }
    }
    if (r == 0) {
      fcntl(fd, F_SETFL, fl & ~O_NONBLOCK);
      int one = 1;
      setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
      fdOut = fd;
      ok = true;
    } else {
      close(fd);
    }
  }
  freeaddrinfo(res);
  if (!ok && err.empty()) err = "Could not connect to " + host;
  return ok;
}

static bool conn_open_new(Conn& c, const Url& u, std::string& err) {
  conn_close(c);
  int fd = -1;
  if (!tcp_connect(u.host, u.port, fd, err)) return false;
  mbedtls_net_init(&c.net);
  c.net.fd = fd;
  c.open = true;
  c.tls = u.tls;
  c.host = u.host;
  c.port = u.port;
  if (!u.tls) return true;

  if (!g_tls_ready) { err = "TLS not initialised"; conn_close(c); return false; }
  mbedtls_ssl_init(&c.ssl);
  c.ssl_inited = true;
  int ret = mbedtls_ssl_setup(&c.ssl, &g_conf);
  if (ret != 0) { err = "ssl_setup: " + mbed_err(ret); conn_close(c); return false; }
  ret = mbedtls_ssl_set_hostname(&c.ssl, u.host.c_str());  // SNI + name check
  if (ret != 0) { err = "set_hostname: " + mbed_err(ret); conn_close(c); return false; }
  mbedtls_ssl_set_bio(&c.ssl, &c.net, mbedtls_net_send, mbedtls_net_recv, mbedtls_net_recv_timeout);

  long long deadline = now_ms() + 25000;
  for (;;) {
    ret = mbedtls_ssl_handshake(&c.ssl);
    if (ret == 0) break;
    if (ret == MBEDTLS_ERR_SSL_WANT_READ || ret == MBEDTLS_ERR_SSL_WANT_WRITE ||
        ret == MBEDTLS_ERR_SSL_TIMEOUT) {
      if (cancelled()) { err = "cancelled"; conn_close(c); return false; }
      if (now_ms() > deadline) { err = "TLS handshake timed out"; conn_close(c); return false; }
      continue;
    }
    err = "TLS handshake failed: " + mbed_err(ret);
    conn_close(c);
    return false;
  }
  uint32_t flags = mbedtls_ssl_get_verify_result(&c.ssl);
  if (time(NULL) < NB_MIN_VALID_EPOCH)
    flags &= ~(uint32_t)(MBEDTLS_X509_BADCERT_EXPIRED | MBEDTLS_X509_BADCERT_FUTURE);
  if (flags != 0) {
    char vb[512];
    mbedtls_x509_crt_verify_info(vb, sizeof vb, "", flags);
    err = std::string("Certificate verification failed: ") + trim(vb);
    conn_close(c);
    return false;
  }
  return true;
}

// >0 bytes read, 0 = EOF, <0 = error (err set)
static int conn_read(Conn& c, unsigned char* buf, size_t len, std::string& err) {
  long long deadline = now_ms() + 30000;
  for (;;) {
    if (cancelled()) { err = "cancelled"; return -1; }
    int r;
    if (c.tls) r = mbedtls_ssl_read(&c.ssl, buf, len);
    else r = mbedtls_net_recv_timeout(&c.net, buf, len, 1000);
    if (r > 0) return r;
    if (r == 0) return 0;
    if (r == MBEDTLS_ERR_SSL_PEER_CLOSE_NOTIFY || r == MBEDTLS_ERR_SSL_CONN_EOF ||
        r == MBEDTLS_ERR_NET_CONN_RESET)
      return 0;
    if (r == MBEDTLS_ERR_SSL_TIMEOUT) {
      if (now_ms() > deadline) { err = "read timed out"; return -1; }
      continue;
    }
    if (r == MBEDTLS_ERR_SSL_WANT_READ || r == MBEDTLS_ERR_SSL_WANT_WRITE ||
        r == MBEDTLS_ERR_SSL_RECEIVED_NEW_SESSION_TICKET)
      continue;
    err = "read failed: " + mbed_err(r);
    return -1;
  }
}

static bool conn_write(Conn& c, const std::string& data, std::string& err) {
  size_t off = 0;
  long long deadline = now_ms() + 30000;
  while (off < data.size()) {
    if (cancelled()) { err = "cancelled"; return false; }
    int r;
    if (c.tls) {
      r = mbedtls_ssl_write(&c.ssl, (const unsigned char*)data.data() + off, data.size() - off);
      if (r == MBEDTLS_ERR_SSL_WANT_READ || r == MBEDTLS_ERR_SSL_WANT_WRITE) {
        if (now_ms() > deadline) { err = "write timed out"; return false; }
        continue;
      }
      if (r < 0) { err = "write failed: " + mbed_err(r); return false; }
    } else {
      r = (int)send(c.net.fd, data.data() + off, data.size() - off, MSG_NOSIGNAL);
      if (r < 0) {
        if (errno == EINTR) continue;
        err = "write failed";
        return false;
      }
    }
    off += (size_t)r;
  }
  return true;
}

// ============================================================================
//  HTTP/1.1
// ============================================================================

typedef std::function<void(long long got, long long total)> ProgFn;

struct Resp {
  int status;
  std::vector<std::pair<std::string, std::string> > hdr;
  std::string body;
  std::string url;
  Resp() : status(0) {}
  std::string header(const char* name) const {
    for (size_t i = 0; i < hdr.size(); ++i)
      if (hdr[i].first == name) return hdr[i].second;
    return std::string();
  }
};

struct Reader {
  Conn* c;
  std::string buf;
  size_t pos;
  bool eof;
  Reader(Conn* cc) : c(cc), pos(0), eof(false) {}
  size_t avail() const { return buf.size() - pos; }
  bool fill(std::string& err) {
    if (pos > 0 && pos == buf.size()) { buf.clear(); pos = 0; }
    unsigned char tmp[8192];
    int r = conn_read(*c, tmp, sizeof tmp, err);
    if (r < 0) return false;
    if (r == 0) { eof = true; return true; }
    buf.append((const char*)tmp, (size_t)r);
    return true;
  }
  bool read_line(std::string& line, std::string& err) {
    for (;;) {
      size_t p = buf.find('\n', pos);
      if (p != std::string::npos) {
        size_t end = p;
        if (end > pos && buf[end - 1] == '\r') --end;
        line.assign(buf, pos, end - pos);
        pos = p + 1;
        return true;
      }
      if (eof) { err = "unexpected end of data"; return false; }
      if (!fill(err)) return false;
    }
  }
};

// 1 = ok, 0 = nothing received (closed / error before any byte), -1 = error
static int read_headers(Reader& rd, std::string& head, std::string& err) {
  for (;;) {
    size_t p = rd.buf.find("\r\n\r\n", rd.pos);
    if (p != std::string::npos) {
      head.assign(rd.buf, rd.pos, p - rd.pos);
      rd.pos = p + 4;
      return 1;
    }
    if (rd.avail() > 65536) { err = "response header too large"; return -1; }
    bool had = rd.avail() > 0;
    std::string e2;
    if (!rd.fill(e2)) { err = e2; return had ? -1 : 0; }
    if (rd.eof) { err = "connection closed by server"; return had ? -1 : 0; }
  }
}

static bool read_body(Reader& rd, bool chunked, long long clen, bool until_close, size_t maxbody,
                      std::string& body, bool& truncated, const ProgFn& prog, std::string& err) {
  truncated = false;
  if (chunked) {
    for (;;) {
      std::string line;
      if (!rd.read_line(line, err)) return false;
      size_t sz = (size_t)strtoul(line.c_str(), NULL, 16);
      if (sz == 0) {
        for (;;) {  // trailers
          std::string t;
          std::string e2;
          if (!rd.read_line(t, e2)) break;
          if (t.empty()) break;
        }
        return true;
      }
      size_t remain = sz;
      while (remain > 0) {
        if (rd.avail() == 0) {
          if (!rd.fill(err)) return false;
          if (rd.eof && rd.avail() == 0) { err = "connection closed inside chunk"; return false; }
        }
        size_t n = std::min(remain, rd.avail());
        if (body.size() < maxbody) {
          body.append(rd.buf, rd.pos, std::min(n, maxbody - body.size()));
          if (body.size() >= maxbody) truncated = true;
        } else {
          truncated = true;
        }
        rd.pos += n;
        remain -= n;
      }
      std::string crlf;
      if (!rd.read_line(crlf, err)) return false;
      if (prog) prog((long long)body.size(), -1);
      if (truncated) return true;
    }
  }
  if (clen >= 0) {
    long long remain = clen;
    while (remain > 0) {
      if (rd.avail() == 0) {
        if (!rd.fill(err)) return false;
        if (rd.eof && rd.avail() == 0) { err = "connection closed before end of body"; return false; }
      }
      size_t n = (size_t)std::min<long long>(remain, (long long)rd.avail());
      if (body.size() < maxbody) {
        body.append(rd.buf, rd.pos, std::min(n, maxbody - body.size()));
        if (body.size() >= maxbody) truncated = true;
      } else {
        truncated = true;
      }
      rd.pos += n;
      remain -= (long long)n;
      if (prog) prog(clen - remain, clen);
      if (truncated) return true;
    }
    return true;
  }
  (void)until_close;
  for (;;) {
    if (rd.avail() > 0) {
      size_t n = rd.avail();
      if (body.size() < maxbody) {
        body.append(rd.buf, rd.pos, std::min(n, maxbody - body.size()));
        if (body.size() >= maxbody) truncated = true;
      } else {
        truncated = true;
      }
      rd.pos += n;
      if (prog) prog((long long)body.size(), -1);
      if (truncated) return true;
    }
    if (rd.eof) return true;
    if (!rd.fill(err)) return false;
  }
}

static bool inflate_body(const std::string& in, bool gz, size_t maxout, std::string& out) {
  int wbits = gz ? (16 + MAX_WBITS) : MAX_WBITS;
  for (int attempt = 0; attempt < 2; ++attempt) {
    out.clear();
    z_stream zs;
    memset(&zs, 0, sizeof zs);
    if (inflateInit2(&zs, wbits) != Z_OK) return false;
    zs.next_in = (Bytef*)in.data();
    zs.avail_in = (uInt)in.size();
    unsigned char buf[16384];
    int ret;
    do {
      zs.next_out = buf;
      zs.avail_out = sizeof buf;
      ret = inflate(&zs, Z_NO_FLUSH);
      if (ret == Z_STREAM_ERROR || ret == Z_NEED_DICT || ret == Z_DATA_ERROR || ret == Z_MEM_ERROR) break;
      out.append((const char*)buf, sizeof buf - zs.avail_out);
      if (out.size() > maxout) break;
    } while (ret == Z_OK);
    inflateEnd(&zs);
    if (ret == Z_DATA_ERROR && !gz && attempt == 0 && out.empty()) {
      wbits = -MAX_WBITS;  // raw deflate (some servers send it without the zlib header)
      continue;
    }
    return !out.empty() || in.empty();
  }
  return false;
}

static bool http_once(const Url& u, const char* accept, size_t maxbody, const ProgFn& prog,
                      Resp& rs, std::string& err, const std::string& method, const std::string& postBody) {
  for (int attempt = 0; attempt < 2; ++attempt) {
    if (cancelled()) { err = "cancelled"; return false; }
    err.clear();
    bool reused = g_conn.open && g_conn.tls == u.tls && g_conn.host == u.host && g_conn.port == u.port;
    if (!reused && !conn_open_new(g_conn, u, err)) return false;

    std::string req = method + " " + u.path + " HTTP/1.1\r\nHost: " + u.hostheader + "\r\nUser-Agent: " +
                      kUserAgent + "\r\nAccept: " + accept +
                      "\r\nAccept-Language: ja,en;q=0.8\r\nAccept-Encoding: gzip\r\n";
    std::string ck = cookie_header(u.host, u.path, u.tls);
    if (!ck.empty()) req += "Cookie: " + ck + "\r\n";
    if (method == "POST") {
      char cl[32];
      snprintf(cl, sizeof cl, "%u", (unsigned)postBody.size());
      req += std::string("Content-Type: application/x-www-form-urlencoded\r\nContent-Length: ") + cl + "\r\n";
    }
    req += "Connection: keep-alive\r\n\r\n";
    if (method == "POST") req += postBody;

    if (!conn_write(g_conn, req, err)) {
      conn_close(g_conn);
      if (reused && !cancelled()) continue;
      return false;
    }

    Reader rd(&g_conn);
    std::string head;
    int hr;
    for (;;) {  // skip 1xx responses
      hr = read_headers(rd, head, err);
      if (hr != 1) break;
      if (head.compare(0, 8, "HTTP/1.1") == 0 && head.size() > 9 && head[9] == '1') continue;
      break;
    }
    if (hr == 0 && reused && !cancelled()) { conn_close(g_conn); continue; }
    if (hr <= 0) {
      conn_close(g_conn);
      if (err.empty()) err = "no response";
      return false;
    }

    // ---- status line + headers
    rs = Resp();
    size_t eol = head.find('\n');
    std::string status = trim(head.substr(0, eol));
    bool http10 = status.compare(0, 8, "HTTP/1.0") == 0;
    size_t sp = status.find(' ');
    rs.status = (sp == std::string::npos) ? 0 : atoi(status.c_str() + sp + 1);
    size_t pos = (eol == std::string::npos) ? head.size() : eol + 1;
    while (pos < head.size()) {
      size_t e2 = head.find('\n', pos);
      if (e2 == std::string::npos) e2 = head.size();
      std::string line = trim(head.substr(pos, e2 - pos));
      pos = e2 + 1;
      size_t colon = line.find(':');
      if (colon == std::string::npos) continue;
      rs.hdr.push_back(std::make_pair(lower(trim(line.substr(0, colon))), trim(line.substr(colon + 1))));
    }
    for (size_t i = 0; i < rs.hdr.size(); ++i)
      if (rs.hdr[i].first == "set-cookie") cookie_store(u.host, u.path, rs.hdr[i].second);

    std::string te = lower(rs.header("transfer-encoding"));
    bool chunked = te.find("chunked") != std::string::npos;
    std::string cl = rs.header("content-length");
    long long clen = cl.empty() ? -1 : atoll(cl.c_str());
    bool nobody = (rs.status == 204 || rs.status == 304 || (rs.status >= 100 && rs.status < 200));
    bool conn_close_hdr = lower(rs.header("connection")).find("close") != std::string::npos;
    bool until_close = !nobody && !chunked && clen < 0;

    std::string body, e3;
    bool truncated = false;
    if (!nobody) {
      if (!read_body(rd, chunked, clen, until_close, maxbody, body, truncated, prog, e3)) {
        conn_close(g_conn);
        err = e3.empty() ? std::string("download failed") : e3;
        if (body.empty()) return false;  // partial bodies are kept, empty ones are an error
        truncated = true;
      }
    }
    bool keep = !http10 && !conn_close_hdr && !until_close && !truncated && rd.avail() == 0 && g_conn.open;
    if (!keep) conn_close(g_conn);

    std::string ce = lower(rs.header("content-encoding"));
    if (!body.empty() && (ce == "gzip" || ce == "x-gzip" || ce == "deflate")) {
      std::string plain;
      if (inflate_body(body, ce != "deflate", maxbody * 2, plain)) body.swap(plain);
    }
    rs.body.swap(body);
    err.clear();
    return true;
  }
  return false;
}

static bool http_get(std::string url, const char* accept, size_t maxbody, const ProgFn& prog,
                     Resp& out, std::string& err, std::string method = "GET", std::string postBody = "") {
  for (int hop = 0; hop <= 10; ++hop) {
    if (cancelled()) { err = "cancelled"; return false; }
    Url u;
    if (!parse_url(url, u)) { err = "Unsupported or invalid URL: " + url; return false; }
    Resp r;
    if (!http_once(u, accept, maxbody, prog, r, err, method, postBody)) return false;
    if (r.status >= 301 && r.status <= 308 && r.status != 304 && r.status != 306) {
      std::string loc = r.header("location");
      if (!loc.empty()) {
        url = resolve_url(url, loc);
        if (r.status == 301 || r.status == 302 || r.status == 303) { method = "GET"; postBody.clear(); }
        continue;
      }
    }
    out = r;
    out.url = url;
    return true;
  }
  err = "Too many redirects";
  return false;
}

// ============================================================================
//  JNI bridge to BrowserView
// ============================================================================

static struct JniCache {
  JavaVM* vm;
  jobject view;
  jmethodID createFont, measureText, drawText, fillRect, drawOval, drawImage, clipRect, restoreClip,
      deleteFont, decodeImage, decodeBody, clearImages, onProgress, onPageLoaded, onLayoutDone;
} J;

static JNIEnv* env() {
  JNIEnv* e = NULL;
  if (J.vm) J.vm->GetEnv(reinterpret_cast<void**>(&e), JNI_VERSION_1_4);
  return e;
}

static void clear_exc(JNIEnv* e) {
  if (e->ExceptionCheck()) {
    e->ExceptionDescribe();
    e->ExceptionClear();
  }
}

static inline jint argb(const litehtml::web_color& c) {
  return (jint)(((unsigned)c.alpha << 24) | ((unsigned)c.red << 16) | ((unsigned)c.green << 8) | c.blue);
}

// ============================================================================
//  litehtml document_container
// ============================================================================

struct ImageEntry {
  std::string url;
  int w, h;
  ImageEntry() : w(0), h(0) {}
};


// ============================================================================
//  Small text helpers: url-encoding, CSS variables, frameset handling
// ============================================================================

static std::string url_encode(const std::string& s) {
  static const char* hex = "0123456789ABCDEF";
  std::string o;
  for (size_t i = 0; i < s.size(); ++i) {
    unsigned char c = (unsigned char)s[i];
    if (isalnum(c) || c == '-' || c == '_' || c == '.' || c == '~') o += (char)c;
    else if (c == ' ') o += '+';
    else { o += '%'; o += hex[c >> 4]; o += hex[c & 15]; }
  }
  return o;
}

// litehtml has no support for CSS custom properties. Resolve var(--x) textually.
typedef std::map<std::string, std::string> VarMap;

static void css_collect_vars(const std::string& css, VarMap& vars) {
  size_t i = 0;
  while ((i = css.find("--", i)) != std::string::npos) {
    if (i > 0) {
      char pc = css[i - 1];
      if (!(pc == ' ' || pc == '{' || pc == ';' || pc == '\n' || pc == '\t' || pc == '\r')) { i += 2; continue; }
    }
    size_t c = css.find(':', i);
    if (c == std::string::npos) break;
    std::string name = trim(css.substr(i, c - i));
    bool ok = name.size() > 2;
    for (size_t k = 0; k < name.size() && ok; ++k)
      if (!(isalnum((unsigned char)name[k]) || name[k] == '-' || name[k] == '_')) ok = false;
    int depth = 0;
    size_t e = c + 1;
    for (; e < css.size(); ++e) {
      if (css[e] == '(') ++depth;
      else if (css[e] == ')') --depth;
      else if (depth <= 0 && (css[e] == ';' || css[e] == '}')) break;
    }
    if (ok) {
      std::string val = trim(css.substr(c + 1, e - c - 1));
      size_t imp = val.find("!important");
      if (imp != std::string::npos) val = trim(val.substr(0, imp));
      if (!val.empty() && !vars.count(name)) vars[name] = val;
    }
    i = e;
  }
}

static std::string css_apply_vars(std::string css, const VarMap& vars) {
  for (int pass = 0; pass < 4; ++pass) {
    size_t i = 0;
    bool changed = false;
    while ((i = css.find("var(", i)) != std::string::npos) {
      if (i > 0 && (isalnum((unsigned char)css[i - 1]) || css[i - 1] == '-' || css[i - 1] == '_')) { i += 4; continue; }
      int depth = 0;
      size_t j = i + 3;
      for (; j < css.size(); ++j) {
        if (css[j] == '(') ++depth;
        else if (css[j] == ')') { if (--depth == 0) break; }
      }
      if (j >= css.size()) break;
      std::string inner = css.substr(i + 4, j - (i + 4));
      size_t comma = inner.find(',');
      std::string name = trim(comma == std::string::npos ? inner : inner.substr(0, comma));
      std::string fb = comma == std::string::npos ? std::string() : trim(inner.substr(comma + 1));
      VarMap::const_iterator it = vars.find(name);
      std::string rep = it != vars.end() ? it->second : fb;
      css.replace(i, j - i + 1, rep);
      i += rep.size();
      changed = true;
    }
    if (!changed) break;
  }
  return css;
}

static void html_collect_vars(const std::string& html, VarMap& vars) {
  std::string lo = lower(html);
  size_t i = 0;
  while ((i = lo.find("<style", i)) != std::string::npos) {
    size_t gt = lo.find('>', i);
    if (gt == std::string::npos) break;
    size_t end = lo.find("</style", gt);
    if (end == std::string::npos) end = html.size();
    css_collect_vars(html.substr(gt + 1, end - gt - 1), vars);
    i = end;
  }
}

static std::string tag_attr(const std::string& tag, const std::string& tagLower, const char* name) {
  std::string key = std::string(name);
  size_t i = 0;
  while ((i = tagLower.find(key, i)) != std::string::npos) {
    bool left = i > 0 && (tagLower[i - 1] == ' ' || tagLower[i - 1] == '\t' || tagLower[i - 1] == '\n' || tagLower[i - 1] == '"' || tagLower[i - 1] == '\'');
    size_t k = i + key.size();
    while (k < tagLower.size() && tagLower[k] == ' ') ++k;
    if (left && k < tagLower.size() && tagLower[k] == '=') {
      ++k;
      while (k < tag.size() && tag[k] == ' ') ++k;
      if (k >= tag.size()) return "";
      if (tag[k] == '"' || tag[k] == '\'') {
        size_t q = tag.find(tag[k], k + 1);
        return tag.substr(k + 1, q == std::string::npos ? std::string::npos : q - k - 1);
      }
      size_t q = k;
      while (q < tag.size() && tag[q] != ' ' && tag[q] != '>' && tag[q] != '/') ++q;
      return tag.substr(k, q - k);
    }
    i += key.size();
  }
  return "";
}

// For <frameset> pages (litehtml cannot show frames) pick the frame that most likely holds the content.
static std::string pick_frame(const std::string& html) {
  std::string lo = lower(html);
  size_t fs = lo.find("<frameset");
  if (fs == std::string::npos) return "";
  size_t body = lo.find("<body");
  if (body != std::string::npos && body < fs) return "";
  std::string best;
  int bestScore = -1;
  size_t i = fs;
  while ((i = lo.find("<frame", i)) != std::string::npos) {
    if (lo.compare(i, 9, "<frameset") == 0) { i += 9; continue; }
    size_t e = lo.find('>', i);
    if (e == std::string::npos) break;
    std::string tag = html.substr(i, e - i), tl = lo.substr(i, e - i);
    std::string src = tag_attr(tag, tl, "src");
    std::string name = lower(tag_attr(tag, tl, "name"));
    if (!src.empty()) {
      int sc = 1;
      const char* good[] = {"main", "body", "content", "right", "center", "page", NULL};
      const char* bad[] = {"menu", "nav", "head", "left", "top", "banner", "side", NULL};
      for (int k = 0; good[k]; ++k) if (name.find(good[k]) != std::string::npos) sc = 3;
      for (int k = 0; bad[k]; ++k) if (name.find(bad[k]) != std::string::npos) sc = 0;
      if (sc >= bestScore) { best = src; bestScore = sc; }
    }
    i = e;
  }
  return best;
}

class Container : public litehtml::document_container {
 public:
  std::string base, title, clicked;
  int vw, vh;
  std::vector<ImageEntry> images;
  std::map<std::string, int> image_index;
  std::vector<int> pending;  // image ids waiting for download
  std::unordered_map<std::string, int> wcache;
  int css_count;
  VarMap vars;
  std::vector<litehtml::element::ptr> fields;               // text inputs / checkboxes (for overlay drawing)
  std::map<const litehtml::element*, std::string> values;   // text typed by the user
  std::map<const litehtml::element*, bool> checked;         // toggled checkboxes / radios
  litehtml::element::ptr pending_input;
  litehtml::uint_ptr overlay_font;
  litehtml::font_metrics overlay_fm;

  Container() : vw(360), vh(640), css_count(0), overlay_font(0) {}

  void clear_forms() {
    fields.clear();
    values.clear();
    checked.clear();
    pending_input.reset();
  }

  void reset(const std::string& b, int w, int h) {
    base = b;
    title.clear();
    clicked.clear();
    vw = w;
    vh = h;
    images.clear();
    image_index.clear();
    pending.clear();
    wcache.clear();
    css_count = 0;
    vars.clear();
    clear_forms();
    JNIEnv* e = env();
    if (e) { e->CallVoidMethod(J.view, J.clearImages); clear_exc(e); }
  }

  int image_id(const char* src, const char* baseurl, bool create) {
    if (!src || !*src) return -1;
    std::string b = (baseurl && *baseurl) ? std::string(baseurl) : base;
    std::string url = resolve_url(b, src);
    size_t h = url.find('#');
    if (h != std::string::npos) url.erase(h);
    if (!starts_with(url, "http://") && !starts_with(url, "https://")) return -1;
    std::map<std::string, int>::iterator it = image_index.find(url);
    if (it != image_index.end()) return it->second;
    if (!create) return -1;
    if (images.size() >= 60) return -1;
    ImageEntry en;
    en.url = url;
    images.push_back(en);
    int id = (int)images.size() - 1;
    image_index[url] = id;
    pending.push_back(id);
    return id;
  }

  // ---- forms (litehtml draws <input> as an empty box; typing is done through an Android dialog)
  static std::string attr_of(const litehtml::element* el, const char* n) {
    const char* a = el->get_attr(n);
    return a ? std::string(a) : std::string();
  }
  static std::string tag_of(const litehtml::element* el) {
    const char* t = el->get_tagName();
    return t ? lower(t) : std::string();
  }
  static std::string field_type(const litehtml::element* el) {
    std::string tag = tag_of(el);
    if (tag == "textarea") return "textarea";
    if (tag == "select") return "select";
    std::string t = lower(attr_of(el, "type"));
    if (tag == "button") return t.empty() ? "submit" : t;
    return t.empty() ? "text" : t;
  }
  bool is_checked(const litehtml::element* el) const {
    std::map<const litehtml::element*, bool>::const_iterator it = checked.find(el);
    if (it != checked.end()) return it->second;
    return el->get_attr("checked") != NULL;
  }
  std::string current_value(const litehtml::element* el) const {
    std::map<const litehtml::element*, std::string>::const_iterator it = values.find(el);
    if (it != values.end()) return it->second;
    return field_type(el) == "textarea" ? std::string() : attr_of(el, "value");
  }
  static litehtml::element::ptr form_of(const litehtml::element::ptr& el) {
    for (litehtml::element::ptr p = el->parent(); p; p = p->parent())
      if (tag_of(p.get()) == "form") return p;
    return litehtml::element::ptr();
  }

  void add_field(const litehtml::element::ptr& el) {
    for (size_t i = 0; i < fields.size(); ++i) if (fields[i] == el) return;
    if (fields.size() < 200) fields.push_back(el);
  }

  void collect_fields(const litehtml::document::ptr& d) {
    const char* sels[] = {"input", "textarea", NULL};
    for (int k = 0; sels[k]; ++k) {
      litehtml::elements_vector v = d->root()->select_all(std::string(sels[k]));
      for (size_t i = 0; i < v.size(); ++i) {
        std::string t = field_type(v[i].get());
        if (t == "hidden" || t == "image" || t == "file") continue;
        add_field(v[i]);
      }
    }
  }

  std::string build_submit(const litehtml::element::ptr& form, const litehtml::element* submitter) {
    std::string body;
    const char* sels[] = {"input", "textarea", "select", "button", NULL};
    for (int k = 0; sels[k]; ++k) {
      litehtml::elements_vector v = form->select_all(std::string(sels[k]));
      for (size_t i = 0; i < v.size(); ++i) {
        const litehtml::element* el = v[i].get();
        std::string name = attr_of(el, "name");
        if (name.empty()) continue;
        std::string t = field_type(el);
        std::string val;
        if (t == "submit" || t == "image" || t == "button" || t == "reset") {
          if (el != submitter || t == "button" || t == "reset") continue;
          val = attr_of(el, "value");
        } else if (t == "checkbox" || t == "radio") {
          if (!is_checked(el)) continue;
          val = attr_of(el, "value");
          if (val.empty()) val = "on";
        } else if (t == "file") {
          continue;
        } else if (t == "select") {
          litehtml::elements_vector opts = v[i]->select_all(std::string("option"));
          bool found = false;
          for (size_t o = 0; o < opts.size() && !found; ++o)
            if (opts[o]->get_attr("selected")) { val = attr_of(opts[o].get(), "value"); found = true; }
          if (!found && !opts.empty()) val = attr_of(opts[0].get(), "value");
        } else {
          val = current_value(el);
        }
        if (!body.empty()) body += '&';
        body += url_encode(name) + "=" + url_encode(val);
      }
    }
    bool post = lower(attr_of(form.get(), "method")) == "post";
    std::string action = attr_of(form.get(), "action");
    std::string url = resolve_url(base, action.empty() ? base : action);
    if (post) return "submit\nPOST\n" + url + "\n" + body;
    size_t q = url.find('?');
    if (q != std::string::npos) url.erase(q);
    size_t h = url.find('#');
    if (h != std::string::npos) url.erase(h);
    return "submit\nGET\n" + url + "?" + body + "\n";
  }

  // What a tap on a form control should do ("" = nothing).
  std::string tap_result(const litehtml::element::const_ptr& over) {
    litehtml::element::ptr cur = std::const_pointer_cast<litehtml::element>(over);
    while (cur) {
      std::string tag = tag_of(cur.get());
      if (tag == "input" || tag == "textarea" || tag == "button" || tag == "select") break;
      if (tag == "a") return "";
      cur = cur->parent();
    }
    if (!cur) return "";
    std::string t = field_type(cur.get());
    if (t == "submit" || t == "image") {
      litehtml::element::ptr form = form_of(cur);
      return form ? build_submit(form, cur.get()) : std::string();
    }
    if (t == "checkbox") { checked[cur.get()] = !is_checked(cur.get()); add_field(cur); return ""; }
    if (t == "radio") {
      litehtml::element::ptr form = form_of(cur);
      if (form) {
        std::string name = attr_of(cur.get(), "name");
        litehtml::elements_vector v = form->select_all(std::string("input"));
        for (size_t i = 0; i < v.size(); ++i)
          if (field_type(v[i].get()) == "radio" && attr_of(v[i].get(), "name") == name) { checked[v[i].get()] = false; add_field(v[i]); }
      }
      checked[cur.get()] = true;
      add_field(cur);
      return "";
    }
    if (t == "button" || t == "reset" || t == "hidden" || t == "file" || t == "select") return "";
    pending_input = cur;
    add_field(cur);
    return "input\n" + t + "\n" + attr_of(cur.get(), "name") + "\n" + current_value(cur.get());
  }

  void draw_overlays(int scrollY) {
    for (size_t i = 0; i < fields.size(); ++i) {
      const litehtml::element* el = fields[i].get();
      litehtml::position pl = el->get_placement();
      if (pl.width <= 4 || pl.height <= 4) continue;
      int x = pl.x, y = pl.y - scrollY;
      if (y + pl.height < 0 || y > vh) continue;
      std::string t = field_type(el);
      if (t == "submit" || t == "button" || t == "reset") {
        std::string label = attr_of(el, "value");
        if (label.empty()) label = t == "submit" ? "Submit" : (t == "reset" ? "Reset" : "");
        if (label.empty()) continue;
        if (!overlay_font) overlay_font = create_font("sans-serif", 14, 400, litehtml::font_style_normal, 0, &overlay_fm);
        if (!overlay_font) return;
        int tw = text_width(label.c_str(), overlay_font);
        clip(x, y, pl.width, pl.height);
        draw_text(0, label.c_str(), overlay_font, litehtml::web_color(0, 0, 0),
                  litehtml::position(x + (pl.width - tw) / 2, y + (pl.height - overlay_fm.height) / 2, tw, overlay_fm.height));
        unclip();
        continue;
      }
      if (t == "checkbox" || t == "radio") {
        if (is_checked(el)) fill_rect((jint)0xFF000000, x + pl.width / 4, y + pl.height / 4, pl.width / 2 + 1, pl.height / 2 + 1);
        continue;
      }
      std::string v = current_value(el);
      if (v.empty()) continue;
      if (t == "password") {
        size_t n = 0;
        for (size_t k = 0; k < v.size(); ++k) if (((unsigned char)v[k] & 0xC0) != 0x80) ++n;
        v.clear();
        for (size_t k = 0; k < n; ++k) v += "\xE2\x80\xA2";
      }
      if (!overlay_font) overlay_font = create_font("sans-serif", 14, 400, litehtml::font_style_normal, 0, &overlay_fm);
      if (!overlay_font) return;
      clip(x, y, pl.width, pl.height);
      draw_text(0, v.c_str(), overlay_font, litehtml::web_color(0, 0, 0),
                litehtml::position(x + 4, y + (pl.height - overlay_fm.height) / 2, pl.width, overlay_fm.height));
      unclip();
    }
  }

  // ---- fonts / text
  litehtml::uint_ptr create_font(const char* face, int size, int weight, litehtml::font_style italic,
                                 unsigned int decoration, litehtml::font_metrics* fm) override {
    JNIEnv* e = env();
    jstring f = new_jstring(e, face);
    jintArray r = (jintArray)e->CallObjectMethod(J.view, J.createFont, f, (jint)size, (jint)weight,
                                                 (jboolean)(italic == litehtml::font_style_italic),
                                                 (jint)decoration);
    e->DeleteLocalRef(f);
    clear_exc(e);
    if (!r) return 0;
    jint v[5];
    e->GetIntArrayRegion(r, 0, 5, v);
    e->DeleteLocalRef(r);
    if (fm) {
      fm->height = v[1];
      fm->ascent = v[2];
      fm->descent = v[3];
      fm->x_height = v[4];
      fm->draw_spaces = true;
    }
    return (litehtml::uint_ptr)(v[0] + 1);
  }

  void delete_font(litehtml::uint_ptr hFont) override {
    JNIEnv* e = env();
    if (!e || !hFont) return;
    e->CallVoidMethod(J.view, J.deleteFont, (jint)(hFont - 1));
    clear_exc(e);
  }

  int text_width(const char* text, litehtml::uint_ptr hFont) override {
    if (!hFont || !text) return 0;
    char key[24];
    snprintf(key, sizeof key, "%u:", (unsigned)hFont);
    std::string k = std::string(key) + text;
    std::unordered_map<std::string, int>::iterator it = wcache.find(k);
    if (it != wcache.end()) return it->second;
    JNIEnv* e = env();
    jstring s = new_jstring(e, text);
    jint w = e->CallIntMethod(J.view, J.measureText, (jint)(hFont - 1), s);
    e->DeleteLocalRef(s);
    clear_exc(e);
    if (wcache.size() > 30000) wcache.clear();
    wcache[k] = (int)w;
    return (int)w;
  }

  void draw_text(litehtml::uint_ptr, const char* text, litehtml::uint_ptr hFont, litehtml::web_color color,
                 const litehtml::position& pos) override {
    if (!hFont || !text || !*text) return;
    JNIEnv* e = env();
    jstring s = new_jstring(e, text);
    e->CallVoidMethod(J.view, J.drawText, (jint)(hFont - 1), argb(color), s, (jint)pos.x, (jint)pos.y);
    e->DeleteLocalRef(s);
    clear_exc(e);
  }

  int pt_to_px(int pt) const override { return (pt * 4 + 1) / 3; }  // 96 dpi CSS pixels
  int get_default_font_size() const override { return 16; }
  const char* get_default_font_name() const override { return "sans-serif"; }

  // Japanese: also break between kana / full-width characters
  void split_text(const char* text, const std::function<void(const char*)>& on_word,
                  const std::function<void(const char*)>& on_space) override {
    std::vector<jchar> u16;
    utf8_to_utf16(text, u16);
    std::vector<jchar> cur;
    auto flush = [&]() {
      if (cur.empty()) return;
      std::string s = u16_to_utf8(cur);
      on_word(s.c_str());
      cur.clear();
    };
    for (size_t i = 0; i < u16.size(); ++i) {
      jchar c = u16[i];
      if (c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f') {
        flush();
        char sp[2] = {(char)c, 0};
        on_space(sp);
      } else if ((c >= 0x3040 && c <= 0x30FF) || (c >= 0x3400 && c <= 0x9FFF) ||
                 (c >= 0xFF00 && c <= 0xFFEF) || (c >= 0xAC00 && c <= 0xD7A3)) {
        flush();
        cur.push_back(c);
        flush();
      } else {
        cur.push_back(c);
      }
    }
    flush();
  }

  static std::string u16_to_utf8(const std::vector<jchar>& v) {
    std::string out;
    for (size_t i = 0; i < v.size(); ++i) {
      unsigned cp = v[i];
      if (cp >= 0xD800 && cp <= 0xDBFF && i + 1 < v.size() && v[i + 1] >= 0xDC00 && v[i + 1] <= 0xDFFF) {
        cp = 0x10000 + ((cp - 0xD800) << 10) + (v[i + 1] - 0xDC00);
        ++i;
      }
      if (cp < 0x80) out += (char)cp;
      else if (cp < 0x800) { out += (char)(0xC0 | (cp >> 6)); out += (char)(0x80 | (cp & 0x3F)); }
      else if (cp < 0x10000) {
        out += (char)(0xE0 | (cp >> 12));
        out += (char)(0x80 | ((cp >> 6) & 0x3F));
        out += (char)(0x80 | (cp & 0x3F));
      } else {
        out += (char)(0xF0 | (cp >> 18));
        out += (char)(0x80 | ((cp >> 12) & 0x3F));
        out += (char)(0x80 | ((cp >> 6) & 0x3F));
        out += (char)(0x80 | (cp & 0x3F));
      }
    }
    return out;
  }

  // ---- drawing primitives
  void fill_rect(jint color, int x, int y, int w, int h) {
    if (w <= 0 || h <= 0 || ((color >> 24) & 0xFF) == 0) return;
    JNIEnv* e = env();
    e->CallVoidMethod(J.view, J.fillRect, color, (jint)x, (jint)y, (jint)w, (jint)h);
    clear_exc(e);
  }

  void draw_list_marker(litehtml::uint_ptr, const litehtml::list_marker& m) override {
    JNIEnv* e = env();
    jint c = argb(m.color);
    switch (m.marker_type) {
      case litehtml::list_style_type_circle:
        e->CallVoidMethod(J.view, J.drawOval, c, (jint)m.pos.x, (jint)m.pos.y, (jint)m.pos.width,
                          (jint)m.pos.height, JNI_FALSE);
        break;
      case litehtml::list_style_type_square:
        fill_rect(c, m.pos.x, m.pos.y, m.pos.width, m.pos.height);
        break;
      default:
        e->CallVoidMethod(J.view, J.drawOval, c, (jint)m.pos.x, (jint)m.pos.y, (jint)m.pos.width,
                          (jint)m.pos.height, JNI_TRUE);
        break;
    }
    clear_exc(e);
  }

  void clip(int x, int y, int w, int h) {
    JNIEnv* e = env();
    e->CallVoidMethod(J.view, J.clipRect, (jint)x, (jint)y, (jint)w, (jint)h);
    clear_exc(e);
  }
  void unclip() {
    JNIEnv* e = env();
    e->CallVoidMethod(J.view, J.restoreClip);
    clear_exc(e);
  }

  void draw_image(int id, int x, int y, int w, int h) {
    if (w <= 0 || h <= 0) return;
    JNIEnv* e = env();
    e->CallVoidMethod(J.view, J.drawImage, (jint)id, (jint)x, (jint)y, (jint)w, (jint)h);
    clear_exc(e);
  }

  void draw_background(litehtml::uint_ptr, const std::vector<litehtml::background_paint>& bgs) override {
    for (size_t n = bgs.size(); n-- > 0;) {
      const litehtml::background_paint& bg = bgs[n];
      if (bg.color.alpha) fill_rect(argb(bg.color), bg.clip_box.x, bg.clip_box.y, bg.clip_box.width, bg.clip_box.height);
      if (bg.image.empty()) continue;
      int id = image_id(bg.image.c_str(), bg.baseurl.c_str(), false);
      if (id < 0 || images[id].w <= 0) continue;
      int iw = bg.image_size.width, ih = bg.image_size.height;
      if (iw <= 0 || ih <= 0) continue;
      int ox = bg.origin_box.x + bg.position_x;
      int oy = bg.origin_box.y + bg.position_y;
      const litehtml::position& cb = bg.clip_box;
      if (cb.width <= 0 || cb.height <= 0) continue;
      clip(cb.x, cb.y, cb.width, cb.height);
      bool rx = bg.repeat == litehtml::background_repeat_repeat || bg.repeat == litehtml::background_repeat_repeat_x;
      bool ry = bg.repeat == litehtml::background_repeat_repeat || bg.repeat == litehtml::background_repeat_repeat_y;
      int x0 = ox, y0 = oy;
      if (rx) x0 = ox - ((ox - cb.x + iw - 1) / iw) * iw;
      if (ry) y0 = oy - ((oy - cb.y + ih - 1) / ih) * ih;
      int tiles = 0;
      for (int y = y0; y < cb.y + cb.height; y += ih) {
        for (int x = x0; x < cb.x + cb.width; x += iw) {
          draw_image(id, x, y, iw, ih);
          if (++tiles > 300) break;
          if (!rx) break;
        }
        if (tiles > 300 || !ry) break;
      }
      unclip();
    }
  }

  void draw_borders(litehtml::uint_ptr, const litehtml::borders& b, const litehtml::position& p, bool) override {
    struct Side { const litehtml::border* b; int x, y, w, h; };
    Side sides[4] = {
        {&b.top, p.x, p.y, p.width, b.top.width},
        {&b.bottom, p.x, p.y + p.height - b.bottom.width, p.width, b.bottom.width},
        {&b.left, p.x, p.y, b.left.width, p.height},
        {&b.right, p.x + p.width - b.right.width, p.y, b.right.width, p.height}};
    for (int i = 0; i < 4; ++i) {
      const litehtml::border* bd = sides[i].b;
      if (bd->width <= 0 || bd->style == litehtml::border_style_none || bd->style == litehtml::border_style_hidden)
        continue;
      fill_rect(argb(bd->color), sides[i].x, sides[i].y, sides[i].w, sides[i].h);
    }
  }

  void set_clip(const litehtml::position& pos, const litehtml::border_radiuses&) override {
    clip(pos.x, pos.y, pos.width, pos.height);
  }
  void del_clip() override { unclip(); }

  // ---- resources
  void load_image(const char* src, const char* baseurl, bool) override { image_id(src, baseurl, true); }

  void get_image_size(const char* src, const char* baseurl, litehtml::size& sz) override {
    int id = image_id(src, baseurl, false);
    if (id >= 0) { sz.width = images[id].w; sz.height = images[id].h; }
    else { sz.width = 0; sz.height = 0; }
  }

  void import_css(litehtml::string& text, const litehtml::string& url, litehtml::string& baseurl) override {
    if (css_count >= 12 || cancelled()) return;
    std::string b = baseurl.empty() ? base : baseurl;
    std::string full = resolve_url(b, url);
    if (!starts_with(full, "http://") && !starts_with(full, "https://")) return;
    ++css_count;
    Resp r;
    std::string err;
    if (!http_get(full, "text/css,*/*;q=0.1", 1024 * 1024, ProgFn(), r, err)) {
      LOGI("css failed %s: %s", full.c_str(), err.c_str());
      return;
    }
    if (r.status != 200) return;
    text = r.body;
    if (text.find("--") != std::string::npos || text.find("var(") != std::string::npos) {
      css_collect_vars(text, vars);
      text = css_apply_vars(text, vars);
    }
    baseurl = full;
  }

  // ---- document events
  void set_caption(const char* caption) override { title = caption ? caption : ""; }
  void set_base_url(const char* base_url) override {
    if (base_url && *base_url) base = resolve_url(base, base_url);
  }
  void link(const std::shared_ptr<litehtml::document>&, const litehtml::element::ptr&) override {}
  void on_anchor_click(const char* url, const litehtml::element::ptr&) override {
    if (!url || !*url || url[0] == '#') return;
    clicked = resolve_url(base, url);
  }
  void set_cursor(const char*) override {}

  void transform_text(litehtml::string& text, litehtml::text_transform tt) override {
    bool start = true;
    for (size_t i = 0; i < text.size(); ++i) {
      char& c = text[i];
      if (tt == litehtml::text_transform_uppercase) { if (c >= 'a' && c <= 'z') c -= 32; }
      else if (tt == litehtml::text_transform_lowercase) { if (c >= 'A' && c <= 'Z') c += 32; }
      else if (tt == litehtml::text_transform_capitalize) {
        if (start && c >= 'a' && c <= 'z') c -= 32;
        start = (c == ' ' || c == '\t' || c == '\n');
      }
    }
  }

  void get_client_rect(litehtml::position& client) const override {
    client.x = 0;
    client.y = 0;
    client.width = vw;
    client.height = vh;
  }

  litehtml::element::ptr create_element(const char*, const litehtml::string_map&,
                                        const std::shared_ptr<litehtml::document>&) override {
    return litehtml::element::ptr();
  }

  void get_media_features(litehtml::media_features& media) const override {
    media.type = litehtml::media_type_screen;
    media.width = vw;
    media.height = vh;
    media.device_width = vw;
    media.device_height = vh;
    media.color = 8;
    media.color_index = 0;
    media.monochrome = 0;
    media.resolution = 96;
  }

  void get_language(litehtml::string& language, litehtml::string& culture) const override {
    language = "en";
    culture = "";
  }
};

static std::mutex g_mutex;  // guards g_container / g_doc (layout thread vs UI thread)
static Container g_container;
static litehtml::document::ptr g_doc;

// ============================================================================
//  Page loading
// ============================================================================

static void j_progress(int p) {
  JNIEnv* e = env();
  e->CallVoidMethod(J.view, J.onProgress, (jint)p);
  clear_exc(e);
}

static void j_layout_done(int h) {
  JNIEnv* e = env();
  e->CallVoidMethod(J.view, J.onLayoutDone, (jint)h);
  clear_exc(e);
}

static std::string error_page(const std::string& url, const std::string& msg) {
  return "<html><head><title>Error</title></head><body><h2>Page load failed</h2><p>" + html_escape(msg) +
         "</p><p>" + html_escape(url) + "</p></body></html>";
}

// Charset conversion is done by Java (it knows Shift_JIS, EUC-JP, ...).
static bool decode_to_utf8(JNIEnv* e, const std::string& data, const std::string& ctype, std::string& out) {
  jbyteArray arr = e->NewByteArray((jsize)data.size());
  if (!arr) { clear_exc(e); return false; }
  e->SetByteArrayRegion(arr, 0, (jsize)data.size(), (const jbyte*)data.data());
  jstring ct = new_jstring(e, ctype.c_str());
  jbyteArray res = (jbyteArray)e->CallObjectMethod(J.view, J.decodeBody, arr, ct);
  e->DeleteLocalRef(arr);
  e->DeleteLocalRef(ct);
  if (e->ExceptionCheck() || !res) { clear_exc(e); return false; }
  jsize n = e->GetArrayLength(res);
  out.resize((size_t)n);
  if (n > 0) e->GetByteArrayRegion(res, 0, n, (jbyte*)&out[0]);
  e->DeleteLocalRef(res);
  if (out.size() >= 3 && (unsigned char)out[0] == 0xEF && (unsigned char)out[1] == 0xBB && (unsigned char)out[2] == 0xBF)
    out.erase(0, 3);
  return true;
}

// Builds the litehtml document (fetching CSS synchronously) and lays it out.
static void build_document(const std::string& html, const std::string& base, int cssW, int cssH,
                           std::vector<std::pair<int, std::string> >& pending) {
  std::lock_guard<std::mutex> lk(g_mutex);
  g_container.clear_forms();
  g_doc.reset();
  g_container.reset(base, cssW, cssH);
  static const std::string master = std::string(litehtml::master_css) + kFormCss;
  std::string src = html;
  if (src.find("var(") != std::string::npos) {
    html_collect_vars(src, g_container.vars);
    src = css_apply_vars(src, g_container.vars);
  } else {
    html_collect_vars(src, g_container.vars);
  }
  litehtml::document::ptr d =
      litehtml::document::createFromString(src.c_str(), &g_container, master.c_str(), kUserCss);
  if (!d) return;
  d->render(cssW);
  g_doc = d;
  g_container.collect_fields(d);
  for (size_t i = 0; i < g_container.pending.size(); ++i) {
    int id = g_container.pending[i];
    pending.push_back(std::make_pair(id, g_container.images[id].url));
  }
  g_container.pending.clear();
}

static void relayout_locked() {
  if (!g_doc) return;
  g_doc->media_changed();
  g_doc->render(g_container.vw);
}

static void load_images(const std::vector<std::pair<int, std::string> >& pending) {
  JNIEnv* e = env();
  int changed = 0;
  for (size_t i = 0; i < pending.size(); ++i) {
    if (cancelled()) return;
    Resp r;
    std::string err;
    if (http_get(pending[i].second, "image/png,image/jpeg,image/gif,image/*;q=0.8,*/*;q=0.5",
                 3 * 1024 * 1024, ProgFn(), r, err) &&
        r.status == 200 && !r.body.empty()) {
      jbyteArray arr = e->NewByteArray((jsize)r.body.size());
      if (arr) {
        e->SetByteArrayRegion(arr, 0, (jsize)r.body.size(), (const jbyte*)r.body.data());
        jintArray wh = (jintArray)e->CallObjectMethod(J.view, J.decodeImage, arr, (jint)pending[i].first);
        e->DeleteLocalRef(arr);
        if (!e->ExceptionCheck() && wh) {
          jint v[2];
          e->GetIntArrayRegion(wh, 0, 2, v);
          std::lock_guard<std::mutex> lk(g_mutex);
          if ((size_t)pending[i].first < g_container.images.size()) {
            g_container.images[pending[i].first].w = v[0];
            g_container.images[pending[i].first].h = v[1];
            ++changed;
          }
        }
        if (wh) e->DeleteLocalRef(wh);
        clear_exc(e);
      } else {
        clear_exc(e);
      }
    }
    if (changed > 0 && (changed >= 4 || i + 1 == pending.size())) {
      int h;
      {
        std::lock_guard<std::mutex> lk(g_mutex);
        relayout_locked();
        h = g_doc ? g_doc->height() : 0;
      }
      j_layout_done(h);
      changed = 0;
    }
  }
}

// ============================================================================
//  JNI entry points
// ============================================================================

#define JFUNC(ret, name) extern "C" JNIEXPORT ret JNICALL Java_com_androidafterlife_modernbrowser_BrowserView_##name

extern "C" JNIEXPORT jint JNICALL JNI_OnLoad(JavaVM* vm, void*) {
  J.vm = vm;
  return JNI_VERSION_1_4;
}

// Returns null on success, otherwise an error message.
JFUNC(jstring, nativeInit)(JNIEnv* e, jobject thiz, jbyteArray ca) {
  jclass cls = e->GetObjectClass(thiz);
  J.view = e->NewGlobalRef(thiz);
#define GM(field, name, sig)                                  \
  J.field = e->GetMethodID(cls, name, sig);                   \
  if (!J.field) { clear_exc(e); return new_jstring(e, "missing Java method " name); }
  GM(createFont, "createFont", "(Ljava/lang/String;IIZI)[I")
  GM(measureText, "measureText", "(ILjava/lang/String;)I")
  GM(drawText, "drawText", "(IILjava/lang/String;II)V")
  GM(fillRect, "fillRect", "(IIIII)V")
  GM(drawOval, "drawOval", "(IIIIIZ)V")
  GM(drawImage, "drawImage", "(IIIII)V")
  GM(clipRect, "clipRect", "(IIII)V")
  GM(restoreClip, "restoreClip", "()V")
  GM(deleteFont, "deleteFont", "(I)V")
  GM(decodeImage, "decodeImage", "([BI)[I")
  GM(decodeBody, "decodeBody", "([BLjava/lang/String;)[B")
  GM(clearImages, "clearImages", "()V")
  GM(onProgress, "onNativeProgress", "(I)V")
  GM(onPageLoaded, "onNativePageLoaded", "(Ljava/lang/String;Ljava/lang/String;)V")
  GM(onLayoutDone, "onNativeLayoutDone", "(I)V")
#undef GM
  jsize n = e->GetArrayLength(ca);
  std::vector<unsigned char> pem((size_t)n);
  if (n > 0) e->GetByteArrayRegion(ca, 0, n, (jbyte*)&pem[0]);
  std::string err = tls_init(pem.empty() ? (const unsigned char*)"" : &pem[0], pem.size());
  if (!err.empty()) return new_jstring(e, err.c_str());
  return NULL;
}

JFUNC(void, nativeSetGeneration)(JNIEnv*, jobject, jint gen) { g_cur_gen.store(gen); }

JFUNC(void, nativeLoad)(JNIEnv* e, jobject, jstring jurl, jstring jbody, jint cssW, jint cssH, jint gen) {
  g_task_gen.store(gen);
  if (cancelled()) return;
  std::string url = jstring_to_utf8(e, jurl);
  std::string method = "GET", postBody;
  if (jbody) { method = "POST"; postBody = jstring_to_utf8(e, jbody); }
  j_progress(5);

  ProgFn prog = [](long long got, long long total) {
    int p = total > 0 ? (int)(10 + 40 * got / total) : 30;
    j_progress(p);
  };
  std::string html, base;
  for (int depth = 0;; ++depth) {
    Resp r;
    std::string err;
    bool ok = http_get(url, "text/html,application/xhtml+xml,text/plain;q=0.9,image/*;q=0.8,*/*;q=0.5",
                       8 * 1024 * 1024, prog, r, err, method, postBody);
    if (cancelled()) return;
    j_progress(55);

    html.clear();
    base = ok ? r.url : url;
    if (!ok) {
      html = error_page(url, err);
    } else {
      std::string ct = lower(r.header("content-type"));
      if (r.status >= 400 && r.body.empty()) {
        char b[64];
        snprintf(b, sizeof b, "HTTP error %d", r.status);
        html = error_page(base, b);
      } else if (starts_with(ct, "image/")) {
        html = "<html><body><img src=\"" + html_escape(base) + "\"></body></html>";
      } else if (ct.empty() || starts_with(ct, "text/html") || starts_with(ct, "application/xhtml") ||
                 starts_with(ct, "application/xml") || starts_with(ct, "text/xml")) {
        if (!decode_to_utf8(e, r.body, ct, html)) html = error_page(base, "Could not decode page");
      } else if (starts_with(ct, "text/")) {
        std::string txt;
        if (!decode_to_utf8(e, r.body, ct, txt)) txt = r.body;
        html = "<html><body><pre>" + html_escape(txt) + "</pre></body></html>";
      } else {
        html = error_page(base, "Unsupported content type: " + ct);
      }
    }
    // frameset pages: litehtml has no frames, show the main frame instead
    std::string fr = (ok && depth < 2) ? pick_frame(html) : std::string();
    if (fr.empty()) break;
    url = resolve_url(base, fr);
    method = "GET";
    postBody.clear();
  }
  j_progress(65);

  std::vector<std::pair<int, std::string> > pending;
  build_document(html, base, cssW, cssH, pending);
  if (cancelled()) return;
  std::string title;
  int h = 0;
  {
    std::lock_guard<std::mutex> lk(g_mutex);
    title = g_container.title;
    h = g_doc ? g_doc->height() : 0;
  }
  jstring ju = new_jstring(e, base.c_str());
  jstring jt = new_jstring(e, title.c_str());
  e->CallVoidMethod(J.view, J.onPageLoaded, ju, jt);
  e->DeleteLocalRef(ju);
  e->DeleteLocalRef(jt);
  clear_exc(e);
  j_layout_done(h);
  j_progress(100);

  load_images(pending);
}

JFUNC(void, nativeRelayout)(JNIEnv*, jobject, jint cssW, jint cssH) {
  int h;
  {
    std::lock_guard<std::mutex> lk(g_mutex);
    g_container.vw = cssW;
    g_container.vh = cssH;
    relayout_locked();
    h = g_doc ? g_doc->height() : 0;
  }
  j_layout_done(h);
}

// Draws the current page. Returns false when the layout thread is busy.
JFUNC(jboolean, nativeDraw)(JNIEnv*, jobject, jint scrollY, jint w, jint h) {
  std::unique_lock<std::mutex> lk(g_mutex, std::try_to_lock);
  if (!lk.owns_lock() || !g_doc) return JNI_FALSE;
  litehtml::position clip(0, 0, w, h);
  g_doc->draw(0, 0, -scrollY, &clip);
  g_container.draw_overlays(scrollY);
  return JNI_TRUE;
}

// A tap. Coordinates are CSS pixels. Returns null (nothing to do) or one of
//   "link\n<absolute url>"
//   "input\n<type>\n<name>\n<current value>"        (Java shows a text dialog)
//   "submit\n<GET|POST>\n<url>\n<urlencoded body>"
JFUNC(jstring, nativeClick)(JNIEnv* e, jobject, jint docX, jint docY, jint clientX, jint clientY) {
  std::unique_lock<std::mutex> lk(g_mutex, std::try_to_lock);
  if (!lk.owns_lock() || !g_doc) return NULL;
  g_container.clicked.clear();
  litehtml::position::vector redraw;
  g_doc->on_lbutton_down(docX, docY, clientX, clientY, redraw);
  g_doc->on_lbutton_up(docX, docY, clientX, clientY, redraw);
  if (!g_container.clicked.empty()) return new_jstring(e, ("link\n" + g_container.clicked).c_str());
  std::string r = g_container.tap_result(g_doc->get_over_element());
  if (r.empty()) return NULL;
  return new_jstring(e, r.c_str());
}

// The text dialog finished. Stores the value; optionally submits the form.
JFUNC(jstring, nativeInputDone)(JNIEnv* e, jobject, jstring jval, jboolean submit) {
  std::unique_lock<std::mutex> lk(g_mutex, std::try_to_lock);
  if (!lk.owns_lock() || !g_doc || !g_container.pending_input) return NULL;
  litehtml::element::ptr el = g_container.pending_input;
  if (jval) g_container.values[el.get()] = jstring_to_utf8(e, jval);
  if (!submit) return NULL;
  litehtml::element::ptr form = Container::form_of(el);
  if (!form) return NULL;
  return new_jstring(e, g_container.build_submit(form, NULL).c_str());
}

JFUNC(jint, nativeContentHeight)(JNIEnv*, jobject) {
  std::unique_lock<std::mutex> lk(g_mutex, std::try_to_lock);
  if (!lk.owns_lock() || !g_doc) return 0;
  return g_doc->height();
}

#ifdef NB_HOST_TEST
// Used only by the host-side test harness (see tests/); never part of the APK.
bool nb_test_http_get(const std::string& url, std::string& body, int& status, std::string& err) {
  Resp r;
  bool ok = http_get(url, "*/*", 8 * 1024 * 1024, ProgFn(), r, err);
  if (ok) { body = r.body; status = r.status; }
  return ok;
}
std::string nb_test_tls_init(const unsigned char* pem, size_t n) { return tls_init(pem, n); }
std::string nb_test_resolve(const std::string& b, const std::string& r) { return resolve_url(b, r); }
#endif
