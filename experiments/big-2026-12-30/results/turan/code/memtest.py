import tracemalloc; tracemalloc.start()
from solve import load
m,c,nb=load(8)
print('n=8 load peak MB', tracemalloc.get_traced_memory()[1]/1e6, 'current', tracemalloc.get_traced_memory()[0]/1e6)
