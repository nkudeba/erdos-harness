"""Generalized spiral (Bauer): equal-area heights, one turn per lattice spacing."""
import numpy as np

def build(n):
    k = np.arange(1, n + 1)
    z = 1 - (2 * k - 1) / n
    t = np.sqrt(n * np.pi) * np.arccos(z)
    s = np.sqrt(1 - z * z)
    return np.stack([s * np.cos(t), s * np.sin(t), z], axis=1).tolist()
