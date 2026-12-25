"""Fibonacci lattice: equal-area heights, golden-angle steps."""
import numpy as np

def build(n):
    k = np.arange(n)
    z = 1 - (2 * k + 1) / n
    t = k * np.pi * (3 - np.sqrt(5))
    s = np.sqrt(1 - z * z)
    return np.stack([s * np.cos(t), s * np.sin(t), z], axis=1).tolist()
