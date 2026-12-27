"""Print a web page as text (stdout only). Usage: python3 webtext.py URL [maxchars]"""
import sys, re, html, urllib.request
UA = "erdos-harness research (non-commercial)"
url = sys.argv[1]; mx = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
req = urllib.request.Request(url, headers={"User-Agent": UA})
try:
    t = urllib.request.urlopen(req, timeout=40).read().decode("utf-8", "replace")
except Exception as e:
    print("NOT READ:", e); sys.exit(1)
t = re.sub(r'(?s)<(script|style).*?</\1>', '', t)
t = re.sub(r'<br\s*/?>|</(p|div|tr|li|h\d)>', '\n', t)
t = html.unescape(re.sub(r'<[^>]+>', '', t))
t = re.sub(r'[ \t]+', ' ', t)
t = re.sub(r'\n\s*\n+', '\n', t)
print(t[:mx])
