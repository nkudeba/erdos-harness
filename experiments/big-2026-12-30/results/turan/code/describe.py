import sys, re, networkx as nx
from canon import decode
def describe(n, code):
    adj = decode(n, code)
    G = nx.Graph(); G.add_nodes_from(range(n))
    for i in range(n):
        for j in range(i + 1, n):
            if (adj[i] >> j) & 1: G.add_edge(i, j)
    parts = []
    iso = 0
    for comp in sorted(nx.connected_components(G), key=len, reverse=True):
        H = G.subgraph(comp)
        k = H.number_of_nodes(); e = H.number_of_edges()
        if k == 1: iso += 1; continue
        degs = sorted((d for _, d in H.degree()), reverse=True)
        if e == k * (k - 1) // 2: name = f'K{k}'
        elif e == k - 1 and degs[0] == k - 1: name = f'K1,{k-1}'
        elif e == k - 1 and degs[0] <= 2: name = f'P{k}'
        elif e == k and max(degs) == 2: name = f'C{k}'
        else: name = f'[{k}v{e}e deg{"".join(map(str,degs))}]'
        parts.append(name)
    if iso: parts.append(f'{iso}K1')
    return ' + '.join(parts)
if __name__ == '__main__':
    n = int(sys.argv[1])
    for line in open(sys.argv[2]):
        m = re.match(r'\s*unresolved: (\d+) (\d+)', line)
        if m: print(m.group(1), describe(n, int(m.group(2))))
