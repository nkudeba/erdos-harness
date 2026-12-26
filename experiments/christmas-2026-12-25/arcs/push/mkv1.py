#!/usr/bin/env python3
"""mkv1.py campaign.log jobs... secs seeds : re-run, with longer time and new seeds, every start whose best run ended at V=1."""
import sys, re
log, secs, seeds = sys.argv[1], sys.argv[-2], int(sys.argv[-1])
src = {}
for jf in sys.argv[2:-2]:
    for l in open(jf):
        p = l.split()
        if len(p) >= 8: src[p[6]] = p
near = set(); done = set()
for l in open(log):
    m = re.match(r"JOB q=\d+ r=\d+ tag=(\S+) seed=\d+ .*bestN=(\d+) lastTarget=\d+ bestV=(\d+)", l)
    if not m: continue
    if m.group(2) != "0": done.add(m.group(1))
    elif m.group(3) == "1": near.add(m.group(1))
for t in sorted(near - done):
    if t not in src: continue
    p = src[t]
    for s in range(11, 11 + seeds):
        print(p[0], p[1], p[2], p[3], secs, s, p[6], "0.5")
