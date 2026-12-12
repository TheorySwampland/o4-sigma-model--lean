# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "scipy"]
# ///
"""Explore the BBV cut resolvent; this does not identify it with a Borel sum.

Run with uv run research/o4-exact-borel-reconstruction/work/contour_probe.py.
The independent TBA discretization and contour discretization share no matrix.
"""

import argparse
import json

import numpy as np
from scipy.linalg import eigvals, solve
from scipy.special import digamma, gammaln, loggamma


def exact_energy(b, size=180):
    node, weight = np.polynomial.legendre.leggauss(size)
    theta, weight = b * node, b * weight
    difference = (theta[:, None] - theta[None, :]) / (2 * np.pi)
    kernel = np.real(digamma(1 + 1j * difference)
                     - digamma(0.5 + 1j * difference)) / np.pi**2
    root = np.sqrt(weight)
    matrix = kernel * root[:, None] * root[None, :]
    source = np.cosh(theta) * root
    return float(8 / np.pi * np.exp(-2 * b)
                 * source @ solve(np.eye(size) - matrix, source,
                                  assume_a="sym"))


def jump(kappa):
    """H(-kappa)/H(kappa), using reflection to avoid negative gamma inputs."""
    z = kappa / 2
    return z * np.exp(2 * (loggamma(0.5 + z) - loggamma(1 + z))) / np.tan(np.pi * z)


def contour_basis(b, count, size, angle, lower=-30.0):
    # A logarithmic trapezoid resolves the Carleman corner at the origin.
    upper = np.log(42 / np.cos(angle))
    coordinate = np.linspace(lower, upper, size)
    step = coordinate[1] - coordinate[0]
    kappa = np.exp(coordinate + 1j * angle) / (2 * b)
    weight = step * kappa * np.exp(-2 * b * kappa) * jump(kappa) / np.pi
    weight[[0, -1]] *= 0.5
    matrix = np.eye(size) + weight[None, :] / (kappa[:, None] + kappa[None, :])
    alpha = np.concatenate(([1.0], -2.0 * np.arange(1, count + 1)))
    source = 1 / (alpha[None, :] - kappa[:, None])
    solution = solve(matrix, source)
    basis = 1 / (alpha[:, None] + alpha[None, :]) + source.T @ (weight[:, None] * solution)
    return basis


def probe(b, count, size, angle):
    basis = contour_basis(b, count, size, angle)
    index = np.arange(1, count + 1, dtype=float)
    stokes = 2 * index * np.exp(2 * (gammaln(2 * index + 1)
                                    - 2 * gammaln(index + 1)
                                    - index * np.log(4)))
    root = np.sqrt(stokes) * np.exp(-2 * b * index)
    interaction = 1j * root[:, None] * basis[1:, 1:] * root[None, :]
    endpoint = root * basis[0, 1:]
    correction = 2j * endpoint @ solve(np.eye(count) - interaction, endpoint)
    energy = -2j * np.exp(-2 * b) + 2 * basis[0, 0] + correction
    exact = exact_energy(b)
    return {
        "B": b, "count": count, "quadrature_size": size, "angle": angle,
        "exact_energy": exact,
        "contour_energy": [float(energy.real), float(energy.imag)],
        "absolute_error": float(abs(energy - exact)),
        "basis_symmetry_error": float(np.max(abs(basis - basis.T))),
        "spectral_radius": float(np.max(abs(eigvals(interaction)))),
        "absolute_matrix_radius": float(np.max(abs(eigvals(abs(interaction))))),
        "cauchy_domination_ratio": float(np.max(abs(basis[1:, 1:])
                                               * 2 * (index[:, None] + index[None, :]))),
        "A11": [float(basis[0, 0].real), float(basis[0, 0].imag)],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--b", nargs="+", type=float, default=[0.1, 0.5, 1.0, 5.0])
    parser.add_argument("--count", type=int, default=80)
    parser.add_argument("--size", type=int, default=500)
    parser.add_argument("--angle", type=float, default=0.6)
    args = parser.parse_args()
    for b in args.b:
        print(json.dumps(probe(b, args.count, args.size, args.angle)), flush=True)


if __name__ == "__main__":
    main()
