"""Cache of lazy4 infos: code -> (codes array('q'), fw bytes, rv bytes).  File cache4_n{n}.pkl.
On first use it imports the lazy2/lazy3-format caches (aut, codes, ws, auts) of the same n."""
import os, pickle
from array import array

def _convert(I, n):
    ah, codes, ws, auts = I
    rv = []
    for w, ag in zip(ws, auts):
        x = w * ag
        assert x % ah == 0
        rv.append(x // ah)
    return ((array('q', codes) if n <= 11 else tuple(codes)), bytes(ws), bytes(rv))

def load_cache(n):
    f = f'cache4_n{n}.pkl'
    if os.path.exists(f):
        with open(f, 'rb') as fh:
            return pickle.load(fh)
    info = {}
    for old in (f'isocache_n{n}.pkl', f'lazy2cache_n{n}.pkl'):
        if os.path.exists(old):
            with open(old, 'rb') as fh:
                d = pickle.load(fh)
            for k, I in d.items():
                if k not in info:
                    info[k] = _convert(I, n)
    return info

def save_cache(n, info):
    f = f'cache4_n{n}.pkl'
    with open(f + '.tmp', 'wb') as fh:
        pickle.dump(info, fh, protocol=pickle.HIGHEST_PROTOCOL)
    os.replace(f + '.tmp', f)
