"""Second Zenodo pass, narrowed queries, UTF-8 output, >= 4 s between calls."""
import json, time, urllib.request, urllib.parse, sys, re, html
sys.stdout.reconfigure(encoding='utf-8')
Q = ['"519638"', '"reciprocal triples"', '"additive triples" AND ("unit fractions" OR harmonic OR reciprocals)',
     '"harmonic series" AND triples', '"unit fractions" AND triples', '("unit fractions" OR "harmonic series" OR reciprocals) AND ("additive triples" OR "x+y=z" OR "x + y = z")',
     '"unit fractions" AND (partition OR partitioned OR tail)']
for q in Q:
    try:
        d = json.loads(urllib.request.urlopen(urllib.request.Request('https://zenodo.org/api/records?size=25&q=' + urllib.parse.quote(q), headers={'User-Agent': 'search-client'}), timeout=40).read())
        print('== zenodo', repr(q), 'total', d['hits']['total'], flush=True)
        for r in d['hits']['hits']:
            m = r.get('metadata', {})
            desc = html.unescape(re.sub(r'<[^>]+>', ' ', m.get('description', '') or ''))
            print('  ', r.get('links', {}).get('self_html', r.get('id')), '|', m.get('title', '')[:140], '|', m.get('publication_date', ''), '|', ' '.join(desc.split())[:220], flush=True)
    except Exception as e:
        print('== zenodo', repr(q), 'ERROR', e, flush=True)
    time.sleep(4)
