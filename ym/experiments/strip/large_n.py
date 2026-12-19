"""The strip of couplings in a solvable asymptotically free theory. Requires NumPy.

The O(N) model on the square lattice at N = infinity with inverse coupling b.
Its squared mass M solves b = average of 1/(4 - 2 cos p - 2 cos q + M). We check
that the vacuum energy continues to |Im b| < 1/4 and not further at weak
coupling, that the mass decays like exp(-2 pi b) = exp(-pi b/(2 * 1/4)), and
that the finite-size part of log Z on an L by L torus is of order exp(-Re R),
R = m(b) L, throughout the strip. Nothing here enters a proof.
"""
import numpy as np

W = 1 / 4


def agm(x, y):
    for _ in range(60):
        r = np.sqrt(x * y + 0j)
        x, y = (x + y) / 2, r if (r / (x + y)).real >= 0 else -r
    return x


def coupling(M):
    """b as a function of M in infinite volume, cut along [-8, 0]."""
    r = np.sqrt(M + 0j) * np.sqrt(M + 8 + 0j)
    return 1 / agm(4 + M, r)


def box(M, L, wrap=True):
    """Coupling and mean log on L by L momenta. One sum is done exactly."""
    a = 4 - 2 * np.cos(2 * np.pi * np.arange(L) / L) + M
    r = np.sqrt(a - 2 + 0j) * np.sqrt(a + 2 + 0j)
    z = (a - r) / 2
    q = z**L if wrap else 0 * z
    return np.mean((1 + q) / (1 - q) / r), np.mean(-np.log(z) + 2 / L * np.log(1 - q))


def solve(f, b, M):
    for _ in range(100):
        h = 1e-6 * abs(M)
        s = (f(M) - b) * 2 * h / (f(M + h) - f(M - h))
        s *= min(1, abs(M) / (2 * abs(s) + 1e-300))
        M = M - s
        if abs(s) < 1e-14 * abs(M):
            break
    return M


def follow(f, b, steps=120):
    """Follow the massive solution from strong coupling, then off the real axis."""
    M, x0 = 4.0, 0.1
    M = solve(f, x0, M)
    for x in np.linspace(x0, b.real, steps)[1:]:
        M = solve(f, x, M)
    for y in np.linspace(0, b.imag, steps)[1:]:
        M = solve(f, b.real + 1j * y, M)
    return M


def remainder(b, L, fine=20001):
    """log Z minus its volume term, per component."""
    M, ML = follow(coupling, b), follow(lambda M: box(M, L)[0], b)
    free = lambda M, e: (b * M - e) / 2
    w = L * L * (free(ML, box(ML, L)[1]) - free(M, box(M, fine, False)[1]))
    return w, np.sqrt(M) * L


if __name__ == "__main__":
    print("edge of the strip      Re b     |Im b|")
    edge = [coupling(-x + 1e-15j) for x in (1e-2, 1e-4, 1e-6, 1e-8)]
    for b in edge:
        print(f"                   {b.real:8.4f} {abs(b.imag):10.6f}")
    assert abs(abs(edge[-1].imag) - W) < 1e-6 and all(abs(b.imag) > W - 1e-6 for b in edge)

    print("\nmass times exp(2 pi b), limit sqrt(32) = 5.65685")
    for b in (0.5, 1.0, 1.5):
        g = np.sqrt(follow(coupling, b + 0j)).real * np.exp(np.pi * b / (2 * W))
        print(f"  b = {b}   {g:.5f}")
    assert abs(g - np.sqrt(32)) < 1e-4

    print("\nL = 54         |log Z - volume term|   exp(-Re R)    R = m L")
    for x in (0.4, 0.5, 0.6):
        for y in (0, 0.4 * W, 0.8 * W, 0.92 * W):
            w, R = remainder(x + 1j * y, 54)
            print(f"  b = {x} + {y:.2f}i   {abs(w):12.3e} {np.exp(-R.real):15.3e}"
                  f"   {R.real:7.2f} {R.imag:+7.2f}i")
            assert abs(w) < 2 * np.sqrt(abs(R)) * np.exp(-R.real) + 1e-10
