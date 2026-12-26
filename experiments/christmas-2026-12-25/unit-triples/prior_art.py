"""Prior-art searches for MO 519638 by topic words (GitHub issues/repos, Zenodo, arXiv).
Unauthenticated public APIs; >= 7 s between GitHub calls, >= 3 s between Zenodo/arXiv calls.
Usage: python -I prior_art.py > prior_art_out.txt"""
import json, time, urllib.request, urllib.parse, re, html, sys
sys.stdout.reconfigure(encoding="utf-8")

UA = {'User-Agent': 'search-client'}

def get(url, accept=None):
    h = dict(UA)
    if accept:
        h['Accept'] = accept
    return urllib.request.urlopen(urllib.request.Request(url, headers=h), timeout=40).read()

GH_ISSUES = [
    '"additive triples" harmonic',
    '"unit fractions" partition triples',
    '"harmonic series" partitioned triples',
    '519638',
    'harmonic quarter additive triples',
    'repo:lefttosolve2/open-math-agents harmonic',
    '"1/a+1/b=1/c"',
    'reciprocals "x+y=z" partition',
    '"egyptian" triples partition harmonic',
]
GH_REPOS = ['unit fractions triples', 'harmonic additive triples', 'egyptian fraction partition', 'harmonic series partition triples']
ZENODO = [
    '("unit fractions" OR "harmonic series" OR reciprocals) AND ("additive triples" OR "x+y=z" OR "x + y = z")',
    '("harmonic series" OR "unit fractions") AND (partition OR partitioned) AND (triples OR triple)',
    '"1/a + 1/b = 1/c" OR "1/x + 1/y = 1/z" OR "1/a+1/b=1/c" OR "1/x+1/y=1/z"',
    '("unit fraction" OR "Egyptian fraction") AND (partition OR tiling OR "exact cover")',
    'mathoverflow 519638',
]
ARXIV = [
    'abs:"unit fractions" AND abs:partition AND abs:triples',
    'abs:"harmonic series" AND abs:partition',
    'abs:"1/a+1/b=1/c"',
    'abs:"reciprocals" AND abs:"additive triples"',
    'abs:"unit fractions" AND abs:"x+y=z"',
    'abs:"Schur" AND abs:"unit fractions"',
]

for q in GH_ISSUES:
    try:
        d = json.loads(get('https://api.github.com/search/issues?per_page=50&q=' + urllib.parse.quote(q), 'application/vnd.github+json'))
        print('== gh-issues', repr(q), 'total', d['total_count'])
        for it in d['items']:
            print('  ', it['html_url'], '|', it['title'][:120], '|', it['created_at'][:10])
    except Exception as e:
        print('== gh-issues', repr(q), 'ERROR', e)
    time.sleep(7)
for q in GH_REPOS:
    try:
        d = json.loads(get('https://api.github.com/search/repositories?per_page=50&q=' + urllib.parse.quote(q), 'application/vnd.github+json'))
        print('== gh-repos', repr(q), 'total', d['total_count'])
        for it in d['items']:
            print('  ', it['html_url'], '|', (it.get('description') or '')[:120], '|', it['created_at'][:10])
    except Exception as e:
        print('== gh-repos', repr(q), 'ERROR', e)
    time.sleep(7)
for q in ZENODO:
    try:
        d = json.loads(get('https://zenodo.org/api/records?size=25&q=' + urllib.parse.quote(q)))
        hits = d['hits']['hits']
        print('== zenodo', repr(q), 'total', d['hits']['total'])
        for r in hits:
            m = r.get('metadata', {})
            desc = re.sub(r'<[^>]+>', ' ', m.get('description', '') or '')
            print('  ', r.get('links', {}).get('self_html', r.get('id')), '|', m.get('title', '')[:120], '|', m.get('publication_date', ''), '|', html.unescape(desc)[:200].replace('\n', ' '))
    except Exception as e:
        print('== zenodo', repr(q), 'ERROR', e)
    time.sleep(4)
for q in ARXIV:
    try:
        x = get('http://export.arxiv.org/api/query?max_results=50&search_query=' + urllib.parse.quote(q)).decode('utf8')
        tot = re.findall(r'<opensearch:totalResults[^>]*>(\d+)<', x)
        print('== arxiv', repr(q), 'total', tot)
        for e in re.findall(r'<entry>(.*?)</entry>', x, re.S):
            t = re.findall(r'<title>(.*?)</title>', e, re.S)[0]
            i = re.findall(r'<id>(.*?)</id>', e)[0]
            s = re.findall(r'<summary>(.*?)</summary>', e, re.S)[0]
            print('  ', i, '|', ' '.join(t.split())[:120], '|', ' '.join(s.split())[:200])
    except Exception as e:
        print('== arxiv', repr(q), 'ERROR', e)
    time.sleep(4)
