"""Frozen simulator: `walkers` independent walks of `steps` steps of +1 or -1. Reports the mean squared distance from the start."""
import random


def simulate(scenario, seed):
    rng, n = random.Random(seed), scenario["steps"]
    return {"msd": sum((2 * bin(rng.getrandbits(n)).count("1") - n) ** 2 for _ in range(scenario["walkers"])) / scenario["walkers"]}
