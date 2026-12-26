"""Second pass of GitHub issue/repo searches (UTF-8 output; the first pass stopped each query at a non-cp1252 title).
>= 8 s between calls (unauthenticated search limit)."""
import json, time, urllib.request, urllib.parse, sys
sys.stdout.reconfigure(encoding='utf-8')
def get(url):
    return json.loads(urllib.request.urlopen(urllib.request.Request(url, headers={'User-Agent': 'search-client', 'Accept': 'application/vnd.github+json'}), timeout=40).read())
Q = [('issues', '"additive triples" harmonic'), ('issues', '"unit fractions" partition triples'),
     ('issues', '"harmonic series" partitioned triples'), ('issues', 'harmonic quarter additive triples'),
     ('issues', '"reciprocal triples"'), ('issues', '"unit fractions" "additive triples"'),
     ('issues', '"egyptian" triples partition harmonic'), ('issues', '519638 mathoverflow'),
     ('repositories', 'harmonic additive triples'), ('repositories', 'reciprocal triples'),
     ('repositories', 'm519638'), ('repositories', 'unit fractions partition')]
for kind, q in Q:
    try:
        d = get(f'https://api.github.com/search/{kind}?per_page=50&q=' + urllib.parse.quote(q))
        print('==', kind, repr(q), 'total', d['total_count'], flush=True)
        for it in d['items']:
            print('  ', it['html_url'], '|', (it.get('title') or it.get('description') or '')[:140], '|', it['created_at'][:10], flush=True)
    except Exception as e:
        print('==', kind, repr(q), 'ERROR', e, flush=True)
    time.sleep(8)
