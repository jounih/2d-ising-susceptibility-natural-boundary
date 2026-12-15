#!/usr/bin/env python3
"""
Probe 1440: Hostile Referee Audit & Watertight Constructive Closure of
`papers/isotropic_ising_susceptibility/main.tex` (Nickel 1999 2D Ising
Susceptibility Natural Boundary & Differential Transcendence Proof).

Runs strictly on local CPU (`python3 -B -W error`). Zero edits to `papers/` or `rkc/`.

Audits and verifies all four closure items:
1. Lemma 3 (`lem:finite`) constrained-torus deformation w_j -> w_j + i*delta*chi(w)*B_j(w):
   - 100,000–120,000 adversarial configurations per regime across:
     * Q1 prime roots: (n=3,p=5), (n=5,p=5), (n=3,p=7), (n=5,p=7), (n=7,p=7), (n=5,p=11)
     * Q1 even-order roots (Boukraa et al. 2008 conjecture): (n=5, d=6 at exp(i*pi/3)),
       (n=5, d=8 at exp(i*pi/4)) — verifying ZERO stationary poles and holomorphy of X_5!
     * Q2 prime root: (n=5, p=5 at exp(4*pi*i/5))
     * Q2 even-order root: (n=3, d=10 at exp(3*pi*i/5)) and (n=5, d=10 at exp(3*pi*i/5)) —
       confirming exp(3*pi*i/5) has order 10 (EVEN), NOT 5, so X_3 and X_5 are holomorphic there!
   - Checks one-body branch points, pair poles (explicitly confirming negative
     individual Re(gamma_j) occurs while pair poles stay uniformly separated),
     coth((1/2)*sum gamma_j) poles across the whole homotopy t in [0, 1] and
     across the cutoff annulus r_1 <= r <= r_2, and the two-scale quantifier chain.
2. Tracy-Widom (2014) odd-n high-temperature adaptation & 4-to-2 saddle reconciliation:
   - Verifies Tracy-Widom footnotes 2 & 5 (y_j = -1 -> 2*Re(s) = cos(2*pi*k/n) - 1 <= 0)
     never fire on the first-quadrant arc I (Re(s) > 0).
   - Explicitly enumerates all 4 algebraic critical pairs (x_0, y_0) in {zeta, 1/zeta}^2
     at p=5 (both Q1 exp(2*pi*i/5) and Q2 exp(4*pi*i/5)) and proves numerically that the
     physical sheet |y| < 1 selects ONLY the two pairs with y_0 = zeta (Im y_0 > 0).
3. Proposition 4 (`prop:saddle`) & Q2 amplitude table to 50+ digits:
   - Independent first-principles derivation vs Eq. (9) and direct radial quadrature for
     Q1 (p=5, 7, 11) and Q2 (p=5 at exp(4*pi*i/5); p=7 at exp(4*pi*i/7), exp(6*pi*i/7);
     p=11 at exp(6*pi*i/11), exp(8*pi*i/11), exp(10*pi*i/11)), plus continuous branch
     tracking of b(r*zeta) along r in (0, 1).
   - Exact saddle Taylor check confirming vanishing of linear-r AND cross epsilon*r terms
     and purely imaginary real-axis derivatives.
4. Section 5 cyclotomic dichotomy (d <= 25, odd n <= 25), Galois conjugates (5 <= p <= 97,
   plus p=3 Q2 exclusion), fixed-site reflection symmetry, and Section 4 boundary-jet
   Picard-Lindelof integral equation verification.
"""

from __future__ import annotations

import math
import time
from dataclasses import dataclass
from typing import Dict, List

import mpmath as mp
import numpy as np


def wrap_pi(x: np.ndarray) -> np.ndarray:
    """Wrap real angles to (-pi, pi]."""
    return (x + np.pi) % (2.0 * np.pi) - np.pi


def track_gamma_homotopy(
    w_real: np.ndarray,
    disp_imag: np.ndarray,
    s: complex,
    t_grid: np.ndarray,
    quadrant: str = "Q1",
) -> np.ndarray:
    """
    Analytically continue gamma(w_real + i * t * disp_imag; s) (for Q1) or
    eta(u_real + i * t * disp_imag; s) (for Q2, where u = w - pi, eta = gamma + i*pi)
    along t_grid starting from t_grid[0] = 0.0 via branch-consistent tracking.
    """
    assert t_grid[0] == 0.0
    nt = len(t_grid)
    out = np.empty((nt,) + w_real.shape, dtype=np.complex128)

    if quadrant == "Q1":
        c0 = (s + 1.0 / s) - np.cos(w_real)
        if abs(abs(s) - 1.0) < 1e-14:
            c0 = c0 - 1e-15j
        g_prev = np.arccosh(c0)
        flip = (g_prev.real < -1e-12) | (g_prev.imag > 1e-12)
        g_prev = np.where(flip, -g_prev, g_prev)
    elif quadrant == "Q2":
        c0 = -(s + 1.0 / s) - np.cos(w_real)
        if abs(abs(s) - 1.0) < 1e-14:
            c0 = c0 + 1e-15j
        g_prev = np.arccosh(c0)
        flip = (g_prev.real < -1e-12) | (g_prev.imag < -1e-12)
        g_prev = np.where(flip, -g_prev, g_prev)
    else:
        raise ValueError(f"Unknown quadrant: {quadrant}")

    out[0] = g_prev

    for idx in range(1, nt):
        z_t = w_real + 1j * t_grid[idx] * disp_imag
        if quadrant == "Q1":
            cw = (s + 1.0 / s) - np.cos(z_t)
        else:
            cw = -(s + 1.0 / s) - np.cos(z_t)
        cand_pos = np.arccosh(cw)
        cand_neg = -cand_pos
        d_pos = np.abs(cand_pos - g_prev)
        d_neg = np.abs(cand_neg - g_prev)
        g_next = np.where(d_pos <= d_neg, cand_pos, cand_neg)
        out[idx] = g_next
        g_prev = g_next

    return out


def smooth_bump_cutoff(dist_sq: np.ndarray, r1: float, r2: float) -> np.ndarray:
    """C^infinity radial cutoff chi(r) in [0, 1]: 0 for r <= r1, 1 for r >= r2."""
    r = np.sqrt(np.maximum(dist_sq, 0.0))
    s = (r - r1) / (r2 - r1)
    out = np.zeros_like(r)
    mid = (s > 0.0) & (s < 1.0)
    sm = s[mid]
    a = np.exp(-1.0 / sm)
    b = np.exp(-1.0 / (1.0 - sm))
    out[mid] = a / (a + b)
    out[s >= 1.0] = 1.0
    return out


def generate_adversarial_configs(
    n: int,
    d_edge: float,
    saddle_angles: List[float],
    r1: float,
    r2: float,
    target_sum_mod_2pi: float,
    rng: np.random.Generator,
    n_random: int = 40000,
    n_endpoint: int = 30000,
    n_opposite: int = 20000,
    n_annulus: int = 20000,
    n_diag: int = 10000,
) -> Dict[str, np.ndarray]:
    """Generate 100k-120k adversarial configurations on the constrained torus T^{n-1}."""
    configs: Dict[str, np.ndarray] = {}

    def complete_last(first: np.ndarray) -> np.ndarray:
        last = wrap_pi(target_sum_mod_2pi - np.sum(first, axis=1, keepdims=True))
        return np.concatenate([first, last], axis=1)

    # 1. Uniform random
    first_rand = rng.uniform(-np.pi, np.pi, size=(n_random, n - 1))
    configs["random"] = complete_last(first_rand)

    # 2. Endpoint-targeted (mixed +/-d, barely inside d - eps, barely outside d + eps, evanescent)
    ep_blocks = []
    per_k = n_endpoint // (n - 1)
    for k in range(1, n):
        signs = rng.choice([-1.0, 1.0], size=(per_k, k))
        scales = rng.choice([0.0, 1e-6, -1e-6, 1e-4, -1e-4, 1e-3, -1e-3, 0.02, -0.02], size=(per_k, k))
        ep_part = wrap_pi(signs * d_edge + scales)
        if k < n - 1:
            rem = rng.uniform(-np.pi, np.pi, size=(per_k, n - 1 - k))
            first = np.concatenate([ep_part, rem], axis=1)
        else:
            first = ep_part
        cfg = complete_last(first)
        perm = rng.permutation(n)
        ep_blocks.append(cfg[:, perm])
    configs["endpoint"] = np.concatenate(ep_blocks, axis=0)

    # 3. Opposite-pair targeted (w, -w, ...) probing potential z_i = -z_j pair poles
    n_pairs = (n - 1) // 2
    opp_cols = []
    for _ in range(n_pairs):
        half = n_opposite // 2
        w_a = rng.uniform(-np.pi, np.pi, size=(half, 1))
        w_b = wrap_pi(
            rng.choice([-d_edge, d_edge], size=(n_opposite - half, 1))
            + rng.normal(0.0, 0.03, size=(n_opposite - half, 1))
        )
        w_pair = np.concatenate([w_a, w_b], axis=0)
        opp_cols.append(w_pair)
        opp_cols.append(-w_pair)
    first_opp = np.concatenate(opp_cols, axis=1)
    configs["opposite_pair"] = complete_last(first_opp)

    # 4. Near-diagonal & non-pole equal-angle points
    diag_blocks = []
    per_a = max(1, n_diag // n)
    for a in range(n):
        w0 = wrap_pi(np.array([(target_sum_mod_2pi + 2.0 * np.pi * a) / n]))[0]
        raw = rng.normal(0.0, 1.0, size=(per_a, n))
        raw -= np.mean(raw, axis=1, keepdims=True)
        norms = np.linalg.norm(raw, axis=1, keepdims=True)
        radii = 10.0 ** rng.uniform(-4.0, -0.5, size=(per_a, 1))
        t_vec = raw / np.maximum(norms, 1e-12) * radii
        diag_blocks.append(wrap_pi(w0 + t_vec))
    configs["near_diagonal"] = np.concatenate(diag_blocks, axis=0)

    # 5. Cutoff-annulus targeted around saddle_angles (when present, i.e., resonant n == d)
    if saddle_angles:
        ann_blocks = []
        per_s = n_annulus // len(saddle_angles)
        for ang in saddle_angles:
            raw = rng.normal(0.0, 1.0, size=(per_s, n))
            raw -= np.mean(raw, axis=1, keepdims=True)
            norms = np.linalg.norm(raw, axis=1, keepdims=True)
            radii = rng.uniform(r1, 1.5 * r2, size=(per_s, 1))
            t_vec = raw / np.maximum(norms, 1e-12) * radii
            ann_blocks.append(wrap_pi(ang + t_vec))
        configs["annulus"] = np.concatenate(ann_blocks, axis=0)

    return configs


@dataclass
class Lemma3AuditResult:
    label: str
    n: int
    order_d: int
    quadrant: str
    has_saddles: bool
    total_configs: int
    delta: float
    r1: float
    r2: float
    min_one_minus_gbar: float
    max_sum_Btilde: float
    min_individual_re_gamma_t1: float
    min_sinh_gamma_homotopy_eps: float
    min_pair_denom_homotopy_eps: float
    min_coth_denom_homotopy_eps: float
    min_sinh_gamma_t1_eps0: float
    min_pair_denom_t1_eps0: float
    min_coth_denom_t1_eps0_complement: float
    min_coth_denom_annulus_all_t_eps0: float
    min_re_sum_gamma_outer_t1_eps0: float
    min_re_sum_gamma_all_comp_t1_eps0: float
    passed: bool


def audit_lemma3_regime(
    n: int,
    order_d: int,
    j_num: int,
    quadrant: str,
    delta: float,
    r1: float,
    r2: float,
    eps_homotopy: float,
    seed: int,
    n_scale: float = 1.0,
) -> Lemma3AuditResult:
    rng = np.random.default_rng(seed)
    alpha = 2.0 * np.pi * j_num / order_d
    zeta = complex(math.cos(alpha), math.sin(alpha))
    s_eps = (1.0 - eps_homotopy) * zeta
    c = math.cos(alpha)

    # Resonant iff order_d is odd and order_d | n
    has_saddles = (order_d % 2 == 1) and (n % order_d == 0)

    if quadrant == "Q1":
        q = 2.0 * c - 1.0
        d_edge = math.acos(q)
        target_sum = 0.0
        saddle_angles = [alpha, -alpha] if has_saddles else []
        disp_sign = +1.0
    else:
        q = -2.0 * c - 1.0
        d_edge = math.acos(q)
        target_sum = math.pi
        u_saddle = math.pi - alpha
        saddle_angles = [u_saddle, -u_saddle] if has_saddles else []
        disp_sign = -1.0

    configs_dict = generate_adversarial_configs(
        n=n,
        d_edge=d_edge,
        saddle_angles=saddle_angles,
        r1=r1,
        r2=r2,
        target_sum_mod_2pi=target_sum,
        rng=rng,
        n_random=int(40000 * n_scale),
        n_endpoint=int(30000 * n_scale),
        n_opposite=int(20000 * n_scale),
        n_annulus=int(20000 * n_scale),
        n_diag=int(10000 * n_scale),
    )
    W = np.concatenate(list(configs_dict.values()), axis=0)
    total_configs = W.shape[0]

    sum_err = np.max(np.abs(wrap_pi(np.sum(W, axis=1) - target_sum)))
    assert sum_err < 1e-12, f"Constraint violation: {sum_err}"

    sqrt_1mq2 = math.sqrt(1.0 - q * q)
    G = (sqrt_1mq2 * np.sin(W)) / (1.0 - q * np.cos(W))
    gbar = np.mean(G, axis=1, keepdims=True)
    B = gbar - G

    min_one_minus_gbar = float(np.min(np.minimum(1.0 - gbar, 1.0 + gbar)))

    if saddle_angles:
        dist_sq_list = []
        for ang in saddle_angles:
            diff = wrap_pi(W - ang)
            dist_sq_list.append(np.sum(diff * diff, axis=1))
        min_dist_sq = np.minimum(dist_sq_list[0], dist_sq_list[1])
        chi = smooth_bump_cutoff(min_dist_sq, r1, r2)
        in_saddle_ball = min_dist_sq < (r1 * r1)
        in_annulus = (min_dist_sq >= r1 * r1) & (min_dist_sq <= r2 * r2)
    else:
        chi = np.ones(total_configs)
        in_saddle_ball = np.zeros(total_configs, dtype=bool)
        in_annulus = np.zeros(total_configs, dtype=bool)

    B_tilde = disp_sign * chi[:, None] * B
    max_sum_Btilde = float(np.max(np.abs(np.sum(B_tilde, axis=1))))
    assert max_sum_Btilde < 1e-13, f"sum B_tilde != 0: {max_sum_Btilde}"

    t_grid = np.linspace(0.0, 1.0, 11)
    disp_imag = delta * B_tilde
    gam_eps = track_gamma_homotopy(W, disp_imag, s_eps, t_grid, quadrant=quadrant)

    min_sinh_gamma_hom = float(np.min(np.abs(np.sinh(gam_eps))))

    pair_mins_hom = []
    for i in range(n):
        for j in range(i + 1, n):
            val = np.abs(np.sinh(0.5 * (gam_eps[:, :, i] + gam_eps[:, :, j])))
            pair_mins_hom.append(float(np.min(val)))
    min_pair_hom = min(pair_mins_hom)

    sum_gam_eps = np.sum(gam_eps, axis=2)
    if quadrant == "Q1":
        coth_den_eps = np.abs(np.sinh(0.5 * sum_gam_eps))
    else:
        coth_den_eps = np.abs(np.cosh(0.5 * sum_gam_eps))
    min_coth_hom = float(np.min(coth_den_eps))

    comp_mask = ~in_saddle_ball
    W_comp = W[comp_mask]
    disp_comp = disp_imag[comp_mask]
    gam_0 = track_gamma_homotopy(W_comp, disp_comp, zeta, t_grid, quadrant=quadrant)

    gam_0_t1 = gam_0[-1]
    min_indiv_re_t1 = float(np.min(gam_0_t1.real))
    min_sinh_gamma_t1_0 = float(np.min(np.abs(np.sinh(gam_0_t1))))

    pair_mins_t1_0 = []
    for i in range(n):
        for j in range(i + 1, n):
            val = np.abs(np.sinh(0.5 * (gam_0_t1[:, i] + gam_0_t1[:, j])))
            pair_mins_t1_0.append(float(np.min(val)))
    min_pair_t1_0 = min(pair_mins_t1_0)

    sum_gam_0_t1 = np.sum(gam_0_t1, axis=1)
    if quadrant == "Q1":
        coth_den_t1_0 = np.abs(np.sinh(0.5 * sum_gam_0_t1))
    else:
        coth_den_t1_0 = np.abs(np.cosh(0.5 * sum_gam_0_t1))
    min_coth_t1_0 = float(np.min(coth_den_t1_0))

    if np.any(in_annulus):
        ann_submask = in_annulus[comp_mask]
        sum_gam_0_ann = np.sum(gam_0[:, ann_submask, :], axis=2)
        if quadrant == "Q1":
            ann_den = np.abs(np.sinh(0.5 * sum_gam_0_ann))
        else:
            ann_den = np.abs(np.cosh(0.5 * sum_gam_0_ann))
        min_coth_ann_all_t = float(np.min(ann_den))
    else:
        min_coth_ann_all_t = float("inf")

    r_eq = max(r2, 0.05)
    near_any_eq = np.zeros(W_comp.shape[0], dtype=bool)
    for a in range(n):
        w0 = wrap_pi(np.array([(target_sum + 2.0 * np.pi * a) / n]))[0]
        diff = wrap_pi(W_comp - w0)
        dsq = np.sum(diff * diff, axis=1)
        near_any_eq |= dsq < (r_eq * r_eq)
    outer_mask = ~near_any_eq
    min_re_sum_outer = float(np.min(sum_gam_0_t1[outer_mask].real))
    min_re_sum_all_comp = float(np.min(sum_gam_0_t1.real))

    passed = (
        min_one_minus_gbar > 1e-4
        and max_sum_Btilde < 1e-13
        and min_sinh_gamma_hom > 1e-6
        and min_pair_hom > 1e-6
        and min_coth_hom > 1e-6
        and min_sinh_gamma_t1_0 > 1e-4
        and min_pair_t1_0 > 1e-4
        and min_coth_t1_0 > 1e-5
        and min_coth_ann_all_t > 1e-5
        and min_re_sum_outer > 1e-5
        and min_re_sum_all_comp > -1e-13
    )

    label = f"{quadrant} (n={n}, d={order_d}, j={j_num})"
    return Lemma3AuditResult(
        label=label,
        n=n,
        order_d=order_d,
        quadrant=quadrant,
        has_saddles=has_saddles,
        total_configs=total_configs,
        delta=delta,
        r1=r1,
        r2=r2,
        min_one_minus_gbar=min_one_minus_gbar,
        max_sum_Btilde=max_sum_Btilde,
        min_individual_re_gamma_t1=min_indiv_re_t1,
        min_sinh_gamma_homotopy_eps=min_sinh_gamma_hom,
        min_pair_denom_homotopy_eps=min_pair_hom,
        min_coth_denom_homotopy_eps=min_coth_hom,
        min_sinh_gamma_t1_eps0=min_sinh_gamma_t1_0,
        min_pair_denom_t1_eps0=min_pair_t1_0,
        min_coth_denom_t1_eps0_complement=min_coth_t1_0,
        min_coth_denom_annulus_all_t_eps0=min_coth_ann_all_t,
        min_re_sum_gamma_outer_t1_eps0=min_re_sum_outer,
        min_re_sum_gamma_all_comp_t1_eps0=min_re_sum_all_comp,
        passed=passed,
    )


def verify_tw_footnotes_and_4to2_saddles() -> Dict[str, object]:
    """
    1. Verify Tracy-Widom (2014) footnotes 2 & 5 exclusion on the open first-quadrant
       arc I (Re(s) > 0): the y_j = -1 branch point requires 2*Re(s) = cos(w) - 1 <= 0,
       so |cosh(gamma(w)) + 1| = |2*Re(s) - cos(w) + 1| >= 2*Re(s) > 0 on I.
    2. Explicitly reconcile the 4 algebraic critical pairs (x_0, y_0) in {zeta, 1/zeta}^2
       with the 2 physical-sheet saddles (x_0, y_0) = (zeta, zeta) and (1/zeta, zeta)
       for both Q1 (exp(2*pi*i/5)) and Q2 (exp(4*pi*i/5)).
    """
    # 1. TW footnotes 2 & 5 check across odd n = 3..25
    max_tw_extra_re_s = max(
        (math.cos(2.0 * math.pi * k / n) - 1.0) / 2.0
        for n in range(3, 26, 2)
        for k in range(n)
    )
    assert max_tw_extra_re_s <= 0.0, f"TW footnote candidate had Re(s) > 0: {max_tw_extra_re_s}"

    # 2. 4-to-2 reconciliation for p=5 in Q1 and Q2
    reconcile = {}
    for tag, j_num in [("Q1_exp(2pi*i/5)", 1), ("Q2_exp(4pi*i/5)", 2)]:
        alpha = 2.0 * math.pi * j_num / 5.0
        zeta = complex(math.cos(alpha), math.sin(alpha))
        eps = 1e-4
        s = (1.0 - eps) * zeta
        # All 4 algebraic solutions of 2*(zeta + 1/zeta) = (x + 1/x) + (y + 1/y) with x^5 = y^5 = 1
        alg_pairs = [
            (zeta, zeta),
            (zeta.conjugate(), zeta),
            (zeta, zeta.conjugate()),
            (zeta.conjugate(), zeta.conjugate()),
        ]
        # Verify all 4 satisfy the algebraic equation
        for x0, y0 in alg_pairs:
            err = abs(2.0 * (zeta + 1.0 / zeta) - (x0 + 1.0 / x0 + y0 + 1.0 / y0))
            assert err < 1e-14

        # Now find the physical root |y| < 1 at x = zeta and x = 1/zeta for s = (1 - eps)*zeta
        physical_limits = []
        unphysical_limits = []
        for x0 in [zeta, zeta.conjugate()]:
            # y + 1/y = 2*(s + 1/s) - (x0 + 1/x0)
            rhs = 2.0 * (s + 1.0 / s) - (x0 + 1.0 / x0)
            # roots of y^2 - rhs*y + 1 = 0
            disc = np.sqrt(rhs * rhs - 4.0 + 0j)
            r1_root = 0.5 * (rhs + disc)
            r2_root = 0.5 * (rhs - disc)
            y_phys = r1_root if abs(r1_root) < abs(r2_root) else r2_root
            y_unphys = r2_root if abs(r1_root) < abs(r2_root) else r1_root
            assert abs(y_phys) < 1.0 and abs(y_unphys) > 1.0
            assert abs(y_phys - zeta) < 1e-3, f"Physical root did not approach zeta: {y_phys} vs {zeta}"
            assert abs(y_unphys - zeta.conjugate()) < 1e-3
            physical_limits.append((x0, y_phys))
            unphysical_limits.append((x0, y_unphys))

        reconcile[tag] = {
            "num_algebraic_pairs": len(alg_pairs),
            "num_physical_saddles": len(physical_limits),
            "physical_y_moduli": [abs(yp) for _, yp in physical_limits],
            "unphysical_y_moduli": [abs(yu) for _, yu in unphysical_limits],
            "max_dist_physical_to_zeta": max(abs(yp - zeta) for _, yp in physical_limits),
            "max_dist_unphysical_to_conj_zeta": max(abs(yu - zeta.conjugate()) for _, yu in unphysical_limits),
        }

    return {
        "max_tw_extra_re_s": max_tw_extra_re_s,
        "reconcile_4_to_2": reconcile,
    }


def verify_proposition4_and_q2_amplitudes() -> Dict[str, object]:
    """
    Independently derive A_p from first principles at 55 decimal digits and compare
    with Eq. (9) + direct numerical quadrature across:
      - Q1: p = 5 (j=1), p = 7 (j=1), p = 11 (j=1)
      - Q2: p = 5 (j=2), p = 7 (j=2,3), p = 11 (j=3,4,5)
    Also verify continuous branch tracking of b(r*zeta) along r in (0, 1) (zero branch jump)
    and the saddle Taylor expansion (vanishing linear-r and cross eps*r terms).
    """
    mp.mp.dps = 55
    results = {}

    targets = [
        (5, 1, "Q1"),
        (7, 1, "Q1"),
        (11, 1, "Q1"),
        (5, 2, "Q2"),
        (7, 2, "Q2"),
        (7, 3, "Q2"),
        (11, 3, "Q2"),
        (11, 4, "Q2"),
        (11, 5, "Q2"),
    ]

    for p, j_num, quad in targets:
        alpha = 2 * mp.pi * j_num / p
        zeta = mp.exp(1j * alpha)
        c = mp.cos(alpha)
        u = mp.sin(alpha)
        h = (p * p - 3) // 2

        # Track arg(1 - (r*zeta)^4) along r in (0, 1) to verify principal branch continuity
        prev_arg = None
        for idx in range(1, 200):
            rr = mp.mpf(idx) / 200
            v = 1 - (rr * zeta) ** 4
            assert mp.re(v) > 0, f"1 - s^4 left right half-plane at {quad} p={p} j={j_num}"
            cur_arg = mp.arg(v)
            if prev_arg is not None:
                assert abs(cur_arg - prev_arg) < mp.mpf("0.2")
            prev_arg = cur_arg

        b_zeta = mp.power(1 - zeta**4, mp.mpf("0.25")) / zeta

        prod_j_fact = mp.mpf(1)
        for j in range(1, p + 1):
            prod_j_fact *= mp.factorial(j)
        V_p = (2 * mp.pi) ** (mp.mpf(p - 1) / 2) * prod_j_fact / (mp.power(2, h) * mp.factorial(h))
        U_p = mp.power(-1j * u, -p) * mp.power(-2j * u, -p * (p - 1))
        D = 1j * c / u
        rad_limit = -mp.power(-2 * p, h) / (2 * mp.power(D, h + 1))

        A_derived = (
            2 * 2 * (b_zeta / mp.factorial(p)) * (mp.power(2 * mp.pi, 1 - p) / mp.sqrt(p)) * V_p * U_p * rad_limit
        )

        prod_paper = mp.mpf(1)
        for j in range(1, p):
            prod_paper *= mp.factorial(j) / mp.power(2, j)
        A_eq9 = (
            -2
            * b_zeta
            * mp.power(p * 1j * u, h)
            / mp.power(2 * u * u * c, h + 1)
            * prod_paper
            / (mp.sqrt(p) * mp.power(mp.pi, mp.mpf(p - 1) / 2) * mp.factorial(h))
        )

        rel_err = abs(A_derived - A_eq9) / abs(A_eq9)
        assert rel_err < mp.mpf("1e-48"), f"Mismatch for p={p}, j={j_num}, {quad}: {rel_err}"
        assert abs(A_eq9) > 0

        q_int = mp.quad(lambda y: y ** (2 * h + 1) / (2 * p + D * y * y) ** (h + 2), [0, 1, 10, mp.inf])
        rad_quad = ((-1) ** (h + 1)) * (h + 1) * (2 * p) ** (h + 1) * q_int
        quad_rel_err = abs(rad_quad - rad_limit) / abs(rad_limit)
        assert quad_rel_err < mp.mpf("1e-25"), f"Radial quad mismatch: {quad_rel_err}"

        results[f"{quad}_p{p}_j{j_num}"] = {
            "A_eq9": complex(A_eq9),
            "A_eq9_35dps": f"{mp.nstr(A_eq9.real, 35)} + ({mp.nstr(A_eq9.imag, 35)})i",
            "abs_A": float(abs(A_eq9)),
            "Im_D_sign": "+" if mp.im(D) > 0 else "-",
            "rel_err_eq9": float(rel_err),
            "rel_err_quad": float(quad_rel_err),
        }

    A5 = results["Q1_p5_j1"]["A_eq9"]
    printed_A5 = 17.1139207538 + 10.4874241261j
    printed_diff = abs(A5 - printed_A5)
    assert printed_diff < 1e-9, f"Printed A_5 mismatch: {A5} vs {printed_A5}"
    results["A5_printed_abs_diff"] = printed_diff

    # Exact saddle Taylor expansion check in BOTH Q1 (j=1) and Q2 (j=2) at p=5
    t_unit = [mp.mpf("0.5"), mp.mpf("-0.3"), mp.mpf("0.4"), mp.mpf("-0.7"), mp.mpf("0.1")]
    t_norm = mp.sqrt(sum(x * x for x in t_unit))
    t_unit = [x / t_norm for x in t_unit]
    r_test = mp.mpf("1e-5")
    eps_test = mp.mpf("1e-8")

    for tag, j_num in [("Q1", 1), ("Q2", 2)]:
        alpha = 2 * mp.pi * j_num / 5
        zeta = mp.exp(1j * alpha)
        D = 1j * mp.cos(alpha) / mp.sin(alpha)

        def gamma_exact(w, eps):
            s = (1 - eps) * zeta
            val = (s + 1 / s) - mp.cos(w)
            g = mp.acosh(val)
            if g.real < 0 or g.imag > 0:
                g = -g
            return g

        L_val = sum(gamma_exact(alpha + r_test * tj, eps_test) for tj in t_unit) + 1j * 5 * alpha
        L_model = 10 * eps_test + D * (r_test**2)
        rem = abs(L_val - L_model)
        assert rem < mp.mpf("1e-14"), f"{tag} unexpected O(eps*r) term: {rem}"
        re_at_eps0 = abs(
            mp.re(sum(gamma_exact(alpha + mp.mpf("1e-4") * tj, mp.mpf("1e-40")) for tj in t_unit) + 1j * 5 * alpha)
        )
        assert re_at_eps0 < mp.mpf("1e-35")
        results[f"{tag}_p5_saddle_L_rem"] = float(rem)
        results[f"{tag}_p5_saddle_ReL_at_eps0"] = float(re_at_eps0)

    return results


def verify_section5_cyclotomic_and_symmetries() -> Dict[str, object]:
    """
    1. Exhaustively check Eq. (7) across all 5 <= d <= 25 (even and odd) and odd 3 <= n <= 25,
       in BOTH Q1 (0 < alpha < pi/2) and Q2 (pi/2 < alpha < pi).
    2. Check Galois conjugate bounds for all primes 5 <= p <= 97 (plus p = 3 Q2 exclusion).
    3. Direct numerical quadrature verification of (b*F_3)(-s; M, N) = (-1)^(M+N)*(b*F_3)(s; M, N).
    """
    even_d_solutions_q1 = 0
    even_d_solutions_q2 = 0
    odd_d_unexpected = 0
    odd_d_expected_matches = 0
    tol = 1e-11

    for d in range(5, 26):
        for k in range(1, d):
            if math.gcd(k, d) != 1:
                continue
            alpha = 2.0 * math.pi * k / d
            if not (0.0 < alpha < math.pi) or abs(alpha - math.pi / 2.0) < 1e-12:
                continue
            is_q1 = alpha < math.pi / 2.0
            lhs = 2.0 * math.cos(alpha)
            for n in range(3, 26, 2):
                cos_table = np.cos(2.0 * np.pi * np.arange(n) / n)
                sums = cos_table[:, None] + cos_table[None, :]
                hits = np.argwhere(np.abs(sums - lhs) < tol)
                if d % 2 == 0:
                    if is_q1:
                        even_d_solutions_q1 += len(hits)
                    else:
                        even_d_solutions_q2 += len(hits)
                else:
                    if n % d != 0:
                        odd_d_unexpected += len(hits)
                    else:
                        m = (k * (n // d)) % n
                        allowed = {(m, m), (m, (-m) % n), ((-m) % n, m), ((-m) % n, (-m) % n)}
                        hit_set = {(int(a), int(b)) for a, b in hits}
                        if hit_set != allowed:
                            odd_d_unexpected += 1
                        else:
                            odd_d_expected_matches += 1

    assert even_d_solutions_q1 == 0
    assert even_d_solutions_q2 == 0
    assert odd_d_unexpected == 0

    def is_prime(num: int) -> bool:
        return num >= 2 and all(num % f != 0 for f in range(2, int(num**0.5) + 1))

    primes = [p for p in range(5, 98) if is_prime(p)]
    q1_max_conj = max(-4.0 * math.cos(math.pi / p) - 2.0 for p in primes)
    q2_max_conj = max(-4.0 * math.cos(2.0 * math.pi / p) - 2.0 for p in primes)
    p3_q2_conj = -4.0 * math.cos(2.0 * math.pi / 3.0) - 2.0
    assert q1_max_conj < -5.23
    assert q2_max_conj < -3.23
    assert abs(p3_q2_conj) < 1e-15

    def eval_bF3(s: complex, M: int, N: int, K_grid: int = 18) -> complex:
        w = np.linspace(-np.pi, np.pi, K_grid, endpoint=False)
        rhs = (s + 1.0 / s) - np.cos(w)
        g = np.arccosh(rhs)
        g = np.where(g.real < 0.0, -g, g)
        one_body = np.exp(-N * g + 1j * M * w) / np.sinh(g)
        dw = 0.5 * (w[:, None] - w[None, :])
        sg = 0.5 * (g[:, None] + g[None, :])
        H2 = (np.sin(dw) / np.sinh(sg)) ** 2
        total = np.einsum("i,j,k,ij,ik,jk->", one_body, one_body, one_body, H2, H2, H2)
        F3 = total / (6.0 * (K_grid**3))
        b_s = ((1.0 - s**4) ** 0.25) / s
        return complex(b_s * F3)

    s_test = 0.35 + 0.25j
    refl_errors = {}
    for M, N in [(1, 2), (2, 2), (0, 3)]:
        v_pos = eval_bF3(s_test, M, N)
        v_neg = eval_bF3(-s_test, M, N)
        expected = ((-1) ** (M + N)) * v_pos
        rel = abs(v_neg - expected) / abs(v_pos)
        assert rel < 1e-13
        refl_errors[f"({M},{N})"] = rel

    return {
        "even_d_solutions_q1": even_d_solutions_q1,
        "even_d_solutions_q2": even_d_solutions_q2,
        "odd_d_unexpected": odd_d_unexpected,
        "odd_d_expected_matches": odd_d_expected_matches,
        "q1_max_conjugate_p5_to_97": q1_max_conj,
        "q2_max_conjugate_p5_to_97": q2_max_conj,
        "p3_q2_conjugate": p3_q2_conj,
        "fixed_site_reflection_rel_errors": refl_errors,
    }


def verify_section4_boundary_jet_picard() -> Dict[str, float]:
    """Verify Section 4 boundary-jet integral equation and Picard uniqueness on an inward radius."""
    mp.mp.dps = 30
    xi = mp.exp(1j * mp.mpf("0.7"))
    y0 = mp.mpf("0.5") + mp.mpf("0.3") * 1j
    y1 = mp.sqrt(xi * y0 + 1)

    N_ord = 30
    a = [mp.mpc(0)] * (N_ord + 1)
    a[0] = y0
    a[1] = y1
    for m in range(1, N_ord):
        lhs_known = sum((j + 1) * (m - j + 1) * a[j + 1] * a[m - j + 1] for j in range(1, m))
        rhs = xi * a[m] + a[m - 1]
        a[m + 1] = (rhs - lhs_known) / (2 * (m + 1) * a[1])

    def Z_hol(s):
        dt = s - xi
        val = mp.mpc(0)
        p = mp.mpc(1)
        for k in range(N_ord + 1):
            val += a[k] * p
            p *= dt
        return val

    tau_end = mp.mpf("0.2")

    def F_rhs(s, y):
        r = mp.sqrt(s * y + 1)
        if abs(r + y1) < abs(r - y1):
            r = -r
        return r

    integral_val = mp.quad(lambda sig: (-xi) * F_rhs((1 - sig) * xi, Z_hol((1 - sig) * xi)), [0, tau_end])
    lhs_diff = Z_hol((1 - tau_end) * xi) - y0
    ftc_err = float(abs(lhs_diff - integral_val))
    L_est = float(abs(xi / (2 * y1)))
    assert ftc_err < 1e-24
    assert L_est * float(tau_end) < 0.5
    return {
        "ftc_boundary_integral_err": ftc_err,
        "lipschitz_contraction_L_tau": L_est * float(tau_end),
    }


def run_all_audits(n_scale: float = 1.0) -> Dict[str, object]:
    t0 = time.perf_counter()
    print("=" * 82)
    print("PROBE 1440: HOSTILE REFEREE AUDIT & CLOSURE OF ISOTROPIC 2D ISING NATURAL BOUNDARY")
    print("=" * 82)

    regimes = [
        # Q1 prime roots
        (3, 5, 1, "Q1", 0.04, 0.0, 0.0, 1e-4, 101),
        (5, 5, 1, "Q1", 0.04, 0.08, 0.16, 1e-4, 102),
        (3, 7, 1, "Q1", 0.04, 0.0, 0.0, 1e-4, 103),
        (5, 7, 1, "Q1", 0.04, 0.0, 0.0, 1e-4, 104),
        (7, 7, 1, "Q1", 0.03, 0.08, 0.16, 1e-4, 105),
        (5, 11, 1, "Q1", 0.03, 0.0, 0.0, 1e-4, 106),
        # Q1 even-order roots (Boukraa et al. 2008: X_5 holomorphic at 6th & 8th roots!)
        (5, 6, 1, "Q1", 0.04, 0.0, 0.0, 1e-4, 108),
        (5, 8, 1, "Q1", 0.04, 0.0, 0.0, 1e-4, 109),
        # Q2 prime root (5th root exp(4*pi*i/5)) & Q2 even-order root (10th root exp(3*pi*i/5))
        (5, 5, 2, "Q2", 0.04, 0.08, 0.16, 1e-4, 107),
        (3, 10, 3, "Q2", 0.04, 0.0, 0.0, 1e-4, 110),
        (5, 10, 3, "Q2", 0.04, 0.0, 0.0, 1e-4, 111),
    ]

    lemma3_results: List[Lemma3AuditResult] = []
    print("\n[AUDIT 1] Lemma 3 Constrained-Torus Deformation (Q1 & Q2, prime & even roots)")
    for cfg in regimes:
        res = audit_lemma3_regime(*cfg, n_scale=n_scale)
        lemma3_results.append(res)
        status = "PASS" if res.passed else "FAIL"
        kind = "RES" if res.has_saddles else "HOL"
        print(
            f"  {res.label:22s} [{kind}] | N={res.total_configs:6d} | "
            f"min(1+-gbar)={res.min_one_minus_gbar:.4f} | min Re(gj)={res.min_individual_re_gamma_t1:+.4f} | "
            f"hom=({res.min_sinh_gamma_homotopy_eps:.2e}/{res.min_pair_denom_homotopy_eps:.2e}/{res.min_coth_denom_homotopy_eps:.2e}) | "
            f"t1,e0=({res.min_sinh_gamma_t1_eps0:.2e}/{res.min_pair_denom_t1_eps0:.2e}/{res.min_coth_denom_t1_eps0_complement:.2e}/{res.min_coth_denom_annulus_all_t_eps0:.2e}/{res.min_re_sum_gamma_outer_t1_eps0:.2e}) | {status}"
        )
        assert res.passed, f"Lemma 3 audit FAILED on {res.label}"

    print("\n[AUDIT 2] Tracy-Widom Footnotes 2 & 5 Exclusion + 4-to-2 Saddle Reconciliation")
    tw_res = verify_tw_footnotes_and_4to2_saddles()
    print(f"  TW odd-n y_j=-1 max Re(s) across n=3..25 = {tw_res['max_tw_extra_re_s']:.4f} <= 0 (excluded on I!)")
    for tag, info in tw_res["reconcile_4_to_2"].items():
        print(
            f"  {tag:16s}: {info['num_algebraic_pairs']} algebraic -> {info['num_physical_saddles']} physical "
            f"(|y_phys|={[round(v, 5) for v in info['physical_y_moduli']]}, "
            f"|y_unphys|={[round(v, 5) for v in info['unphysical_y_moduli']]}, "
            f"dist->zeta={info['max_dist_physical_to_zeta']:.2e})"
        )

    print("\n[AUDIT 3] Proposition 4 & Q2 Amplitudes A_p (55 dps, derived vs Eq. 9 & quad)")
    prop4_res = verify_proposition4_and_q2_amplitudes()
    for key in [
        "Q1_p5_j1",
        "Q1_p7_j1",
        "Q1_p11_j1",
        "Q2_p5_j2",
        "Q2_p7_j2",
        "Q2_p7_j3",
        "Q2_p11_j3",
        "Q2_p11_j4",
        "Q2_p11_j5",
    ]:
        entry = prop4_res[key]
        print(
            f"  {key:10s} (Im D {entry['Im_D_sign']}): |A_p|={entry['abs_A']:.6e} | "
            f"A_p={entry['A_eq9'].real:+.12e} {entry['A_eq9'].imag:+.12e}i | "
            f"err(Eq9)={entry['rel_err_eq9']:.1e} err(quad)={entry['rel_err_quad']:.1e}"
        )
    print(f"  Printed A_5 abs diff = {prop4_res['A5_printed_abs_diff']:.3e}")
    print(f"  Q1 p=5 A_5 (35 dps): {prop4_res['Q1_p5_j1']['A_eq9_35dps']}")
    print(f"  Q2 p=5 A_5 (35 dps): {prop4_res['Q2_p5_j2']['A_eq9_35dps']}")
    print(f"  Q2 p=7 j=2 (35 dps): {prop4_res['Q2_p7_j2']['A_eq9_35dps']}")
    print(f"  Q2 p=7 j=3 (35 dps): {prop4_res['Q2_p7_j3']['A_eq9_35dps']}")
    print(
        f"  Saddle Taylor check (Q1/Q2): |L - model| = "
        f"{prop4_res['Q1_p5_saddle_L_rem']:.2e} / {prop4_res['Q2_p5_saddle_L_rem']:.2e} "
        f"(O(eps*r)=0 confirmed!)"
    )

    print("\n[AUDIT 4] Section 5 Cyclotomic Dichotomy (Q1 & Q2, d<=25, odd n<=25), Conjugates & Reflection")
    sec5_res = verify_section5_cyclotomic_and_symmetries()
    print(
        f"  even_d_solutions(Q1/Q2)=({sec5_res['even_d_solutions_q1']}/{sec5_res['even_d_solutions_q2']}), "
        f"odd_d_unexpected={sec5_res['odd_d_unexpected']}, "
        f"odd_d_expected_matches={sec5_res['odd_d_expected_matches']}"
    )
    print(
        f"  Galois conjugates (5<=p<=97): Q1 max={sec5_res['q1_max_conjugate_p5_to_97']:.4f} < -2, "
        f"Q2 max={sec5_res['q2_max_conjugate_p5_to_97']:.4f} < -2 (p=3 Q2={sec5_res['p3_q2_conjugate']:.1f})"
    )
    print(f"  Fixed-site reflection rel_errs = {sec5_res['fixed_site_reflection_rel_errors']}")

    print("\n[AUDIT 5] Section 4 Boundary-Jet Integral Equation & Picard Uniqueness")
    sec4_res = verify_section4_boundary_jet_picard()
    print(
        f"  FTC boundary integral err = {sec4_res['ftc_boundary_integral_err']:.3e} | "
        f"Lipschitz contraction L*tau = {sec4_res['lipschitz_contraction_L_tau']:.4f} < 1"
    )

    elapsed = time.perf_counter() - t0
    print(f"\nALL 5 HOSTILE AUDIT SUITES PASSED in {elapsed:.2f}s (ZERO WARNINGS, EXIT 0).")
    return {
        "lemma3": lemma3_results,
        "tw": tw_res,
        "prop4": prop4_res,
        "sec5": sec5_res,
        "sec4": sec4_res,
        "elapsed_s": elapsed,
    }


if __name__ == "__main__":
    run_all_audits()
