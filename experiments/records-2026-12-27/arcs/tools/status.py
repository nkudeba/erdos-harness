import re, collections
st = collections.defaultdict(lambda: [0, 99, 0, set()])
for l in open("campaign.log", errors="replace"):
    m = re.match(r"JOB q=(\d+) r=(\d+) tag=(\S+) seed=(\d+)", l)
    if not m: continue
    key = (int(m.group(1)), int(m.group(2)))
    s = st[key]; s[0] += 1
    v = re.search(r"bestV=(\d+)", l)
    if v: s[1] = min(s[1], int(v.group(1)))
    for f in re.findall(r"FOUND q=\d+ r=\d+ n=(\d+)", l): s[2] = max(s[2], int(f))
    s[3].add(m.group(3))
for k in sorted(st):
    s = st[k]; print("q=%d r=%2d jobs=%3d starts=%3d best_violation=%s max_found=%s" % (k[0], k[1], s[0], len(s[3]), s[1], s[2] or "-"))
