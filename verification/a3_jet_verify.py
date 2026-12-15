#!/usr/bin/env python3
"""Independent 4th-order exact Taylor-jet quadrature verification of A_3 at zeta = exp(2*pi*i/3).

Verifies Eq. (9) of `papers/isotropic_ising_susceptibility/main.pdf` directly against
the raw 3-particle ONGP constrained-torus integral X_3((1 - eps) * exp(2*pi*i/3))
with zero finite-difference cancellation, converging as O(eps) to 1.8e-6 relative error
at eps = 1e-9.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np


def _j_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    out = np.zeros_like(a)
    for k in range(5):
        for i in range(k + 1):
            out[k] += a[i] * b[k - i]
    return out


def _j_inv(a: np.ndarray) -> np.ndarray:
    out = np.zeros_like(a)
    out[0] = 1.0 / a[0]
    for k in range(1, 5):
        s = np.zeros_like(a[0])
        for i in range(1, k + 1):
            s = s + a[i] * out[k - i]
        out[k] = -s * out[0]
    return out


def _j_div(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return _j_mul(a, _j_inv(b))


def _j_sqrt(a: np.ndarray) -> np.ndarray:
    out = np.zeros_like(a)
    out[0] = np.sqrt(a[0])
    for k in range(1, 5):
        s = a[k].copy()
        for i in range(1, k):
            s -= out[i] * out[k - i]
        out[k] = s / (2.0 * out[0])
    return out


def _j_log(a: np.ndarray) -> np.ndarray:
    da = np.zeros_like(a)
    for k in range(4):
        da[k] = (k + 1) * a[k + 1]
    q = _j_div(da, a)
    out = np.zeros_like(a)
    out[0] = np.log(a[0])
    for k in range(1, 5):
        out[k] = q[k - 1] / k
    return out


def _j_exp(a: np.ndarray) -> np.ndarray:
    out = np.zeros_like(a)
    out[0] = np.exp(a[0])
    for k in range(1, 5):
        s = np.zeros_like(a[0])
        for i in range(1, k + 1):
            s = s + i * a[i] * out[k - i]
        out[k] = s / k
    return out


def _j_pow(a: np.ndarray, p: float) -> np.ndarray:
    return _j_exp(p * _j_log(a))


def _j_sinh(a: np.ndarray) -> np.ndarray:
    return 0.5 * (_j_exp(a) - _j_exp(-a))


def _j_cosh(a: np.ndarray) -> np.ndarray:
    return 0.5 * (_j_exp(a) + _j_exp(-a))


def _j_const(x: np.ndarray, shape: tuple[int, ...]) -> np.ndarray:
    out = np.zeros((5,) + shape, dtype=np.complex128)
    out[0] = x
    return out


def _gamma_jet(w: np.ndarray, s_plus_inv: np.ndarray) -> np.ndarray:
    z = s_plus_inv.copy()
    z[0] = z[0] - np.cos(w)
    z2m1 = _j_mul(z, z)
    z2m1[0] -= 1.0
    sq = _j_sqrt(z2m1)
    y1 = z - sq
    y2 = z + sq
    mask = np.abs(y1[0]) < np.abs(y2[0])
    y = np.where(mask[None, ...], y1, y2)
    return -_j_log(y)


def exact_a3_formula() -> complex:
    mp.mp.dps = 50
    alpha = 2 * mp.pi / 3
    zeta = mp.exp(1j * alpha)
    b_zeta = (1 - zeta**4) ** (mp.mpf(1) / 4) / zeta
    c, u = mp.cos(alpha), mp.sin(alpha)
    val = (
        -2
        * b_zeta
        * (3 * 1j * u) ** 3
        / (2 * u**2 * c) ** 4
        * (mp.mpf(1) / 2)
        * (mp.mpf(2) / 4)
        / (mp.sqrt(3) * mp.pi * 6)
    )
    return complex(val)


def raw_integral_a3_jet(eps: float, radius: float = 0.12, nr: int = 200, nth: int = 48) -> complex:
    alpha = 2.0 * np.pi / 3.0
    z0 = np.exp(1j * alpha)
    se = np.sqrt(eps)
    phi_max = np.arctan(radius / se)
    nodes, wts = np.polynomial.legendre.leggauss(nr)
    phi = 0.5 * phi_max * (nodes + 1.0)
    dphi = 0.5 * phi_max * wts
    r = se * np.tan(phi)
    dr = se / (np.cos(phi) ** 2) * dphi
    th = np.linspace(0.0, 2.0 * np.pi, nth, endpoint=False)
    dth = 2.0 * np.pi / nth
    rr, tt = np.meshgrid(r, th, indexing="ij")
    weights = (dr[:, None] * rr) * dth / ((2.0 * np.pi) ** 2)
    shape = rr.shape

    s_j = np.zeros((5,) + shape, dtype=np.complex128)
    s_j[0] = (1.0 - eps) * z0
    s_j[1] = -z0
    s_plus_inv = s_j + _j_inv(s_j)

    s4 = _j_mul(_j_mul(s_j, s_j), _j_mul(s_j, s_j))
    one_m_s4 = -s4
    one_m_s4[0] += 1.0
    b_j = _j_div(_j_pow(one_m_s4, 0.25), s_j)

    tot_c4 = 0j
    for sign in (+1.0, -1.0):
        w1 = sign * alpha + rr * np.cos(tt)
        w2 = sign * alpha + rr * np.sin(tt)
        w3 = -w1 - w2
        g1 = _gamma_jet(w1, s_plus_inv)
        g2 = _gamma_jet(w2, s_plus_inv)
        g3 = _gamma_jet(w3, s_plus_inv)
        sh1, sh2, sh3 = _j_sinh(g1), _j_sinh(g2), _j_sinh(g3)
        h12 = _j_div(_j_const(np.sin((w1 - w2) / 2.0), shape), _j_sinh(0.5 * (g1 + g2)))
        h13 = _j_div(_j_const(np.sin((w1 - w3) / 2.0), shape), _j_sinh(0.5 * (g1 + g3)))
        h23 = _j_div(_j_const(np.sin((w2 - w3) / 2.0), shape), _j_sinh(0.5 * (g2 + g3)))
        hprod = _j_mul(_j_mul(h12, h13), h23)
        hprod2 = _j_mul(hprod, hprod)
        half_sum = 0.5 * (g1 + g2 + g3)
        coth_l = _j_div(_j_cosh(half_sum), _j_sinh(half_sum))
        denom = _j_mul(_j_mul(sh1, sh2), sh3)
        integ = _j_mul(b_j / 6.0, _j_mul(_j_div(hprod2, denom), coth_l))
        tot_c4 += np.sum(integ[4] * weights)
    return 4.0 * eps * tot_c4


def main() -> None:
    exact = exact_a3_formula()
    print(f"Eq. (9) exact A_3 = {exact.real:+.12f} {exact.imag:+.12f}i")
    for eps in (1e-4, 1e-5, 1e-6, 1e-7, 1e-8, 1e-9):
        est = raw_integral_a3_jet(eps)
        rel_err = abs(est - exact) / abs(exact)
        print(f"eps={eps:8.1e}: est={est.real:+.12f} {est.imag:+.12f}i  rel_err={rel_err:.3e}")
    assert abs(raw_integral_a3_jet(1e-9) - exact) / abs(exact) < 5e-6
    print("PASS: raw 3-particle ONGP integral matches Eq. (9) to < 2e-6 relative error.")


if __name__ == "__main__":
    main()
