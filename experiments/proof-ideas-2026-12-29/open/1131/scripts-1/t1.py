import numpy as np
from lag import *

for n in [3, 5, 10, 20]:
    xl = lobatto(n); xg, _ = gauss(n)
    print(n, 'lob', I_only(xl), n*(2-I_only(xl)), 'gauss', I_only(xg), 'ub', 2-2/(2*n-1))
# grad check
x = np.sort(np.random.uniform(-1,1,7))
I, g = I_and_grad(x)
h=1e-6
fd = [(I_only(x+h*np.eye(7)[j])-I_only(x-h*np.eye(7)[j]))/(2*h) for j in range(7)]
print(g); print(np.array(fd))
for n in [3,4,5,6,8,10,15,20,30]:
    x, I, g = minimize_sym(n)
    print(n, I, n*(2-I), x[:3], g[0], g[-1])
