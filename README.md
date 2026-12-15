# 2D Square-Lattice Ising Susceptibility: Natural Boundary, Differential Transcendence & Kramers–Wannier Duality

Research manuscripts, standalone numerical verification scripts, and zero-Mathlib Lean 4.37 formal certificates for the isotropic two-dimensional square-lattice Ising model magnetic susceptibility.

> **Transparency note:** These manuscripts were developed by Jouni Helminen with substantial assistance from AI systems (Google Gemini, OpenAI Codex, and Anthropic Claude), and have been audited by multiple independent AI referee passes plus reproducible numerical and Lean 4.37 checks. They have **not yet been peer-reviewed by human specialists**; critical feedback and counterexamples are warmly welcomed (`jouni@helminen.co`).

---

## Papers

### 1. Main Paper — High-Temperature Natural Boundary & Differential Transcendence (18 pages)
- **PDF:** [`papers/isotropic_ising_susceptibility/main.pdf`](papers/isotropic_ising_susceptibility/main.pdf)
- **LaTeX:** [`papers/isotropic_ising_susceptibility/main.tex`](papers/isotropic_ising_susceptibility/main.tex) + [`appendix_tw.tex`](papers/isotropic_ising_susceptibility/appendix_tw.tex)
- **Summary:** Proposes a complete proof that the high-temperature reduced bulk susceptibility $X_+(s) = \chi_+(\beta)/\beta$ ($s = \sinh(2J\beta)$) of the isotropic 2D square-lattice Ising model has the unit circle $|s| = 1$ as an analytic natural boundary (Nickel 1999/2000) and satisfies no algebraic differential equation over $\mathbb{C}(s)$ (Guttmann–Jensen–Maillard–Pantone 2016).
  - **Section 2 (Proposition 2):** Uniform fixed-site contour deformation and on-shell bordered Cauchy–Pfaffian determinant bound giving continuous $C^k$ extension of the infinite tail $\sum_{n \ge m} X_n$ whenever $m^2/2 > k + 2$.
  - **Section 3 & Appendix A (two independent proofs of Lemma 3):** A closed-cycle constrained-torus homotopy in Section 3 (proving holomorphy of lower odd sectors $n < p$ and isolating the two physical saddles in $X_p$), plus a completely independent, contour-free Tracy–Widom-style proof across both upper quadrants in Appendix A.
  - **Section 4–5:** Graded $C^r$-arc obstruction to nonlinear ADEs (Lemma 5), full-circle parity dichotomy via mod-2 cyclotomic reduction (every even-order root is a point of holomorphy for every odd sector), and explicit leading logarithmic amplitudes including $A_3 = 0.7725483531 - 0.5927972008\,i$ at $e^{2\pi i/3}$ ($C^{38}$ remainder), $A_5^{\mathrm{Q1}} = 17.1139207538 + 10.4874241261\,i$ at $e^{2\pi i/5}$, and $A_5^{\mathrm{Q2}} = 0.0738772997 - 0.0864992044\,i$ at $e^{4\pi i/5}$ ($C^{110}$ remainders).

### 2. Companion Paper — Low-Temperature $\chi_-$, Kramers–Wannier Independence, Hyperbolic Nome Boundary & Non-Cyclotomic $s_*$ (16 pages)
- **PDF:** [`papers/ising_kramers_wannier_duality/main.pdf`](papers/ising_kramers_wannier_duality/main.pdf)
- **LaTeX:** [`papers/ising_kramers_wannier_duality/main.tex`](papers/ising_kramers_wannier_duality/main.tex)
- **Summary:**
  - **Theorem 1:** Low-temperature even-sector blowups at $\zeta_{2p}$ ($p \ge 5$ prime) and **joint Kramers–Wannier differential algebraic independence** of $(X_+(s), X_-(s))$ on the common dual disk $|s| < 1$ via an inward radial $C^k$ bootstrap (no continuation outside $|s| \le 1$).
  - **Theorem 2:** Under $m = s^4 = \lambda(\tau) = \theta_2(q)^4/\theta_3(q)^4$, the unit circle $|s| = 1$ pulls back to the **exact hyperbolic geodesic semicircle $|\tau - 1| = 1$**, attaining minimum nome radius $|q|_{\min} = e^{-\pi} \approx 0.043214$ at the four lemniscatic CM points $s = e^{i\pi(2j+1)/4}$ ($23\times$ inside $|q| = 1$), with $(X_+(q), X_-(q))$ jointly differentially transcendental over the full quasimodular ring $\mathbb{C}(q, E_2, E_4, E_6)$.
  - **Theorem 3:** Jordan-totient $J_2(n)$ and Cohen–Ramanujan power sums of Nickel's resonance locus, complete Conway–Jones classification of primitive off-diagonal cyclotomic collisions (only $(4,0,1)\mapsto q=6$ and $(4,1,2)\mapsto q=3$), and 60-digit verification of the non-cyclotomic golden-ratio singularity $s_* = (-1 + i\sqrt{15})/4$ ($C_* = \tfrac12 c_5(1) = -\tfrac12$, four saddles adding $4\times$ constructively to $A_5(s_*) = 10.6005455129 - 6.0559513784\,i$, $C^{110}$ remainder in $X_+$).
  - **Theorem 4 & Open Problem 8:** Non-D-finiteness of the Borel transforms $\mathcal{B}X_\pm(z)$, 85-digit degree-$\le 3$ jet-rank evidence from a 69-term first-principles Perk solver, and the universal third-order single-ray Hankel identity $(z y'/y)'' = 0$.

---

## Reproducible Verification & Formal Lean 4.37 Certificate

### Lean 4.37 (`leanchecker --fresh`, Zero Mathlib, Zero `sorry`/`axiom`)
[`lean/IsingNickelRamanujanCyclotomic1445.lean`](lean/IsingNickelRamanujanCyclotomic1445.lean) certifies the discrete, cyclotomic, and polynomial cores (Kramers–Wannier bootstrap threshold, odd/even parity non-divisibility, Jordan totient $J_2$, pure-integer infinite-order proof for $s_*$, Conway–Jones collisions, Maillard–Boukraa real-ray map, and universal single-ray Hankel trap):

```bash
mkdir -p /tmp/ising_lean
lean -DwarningAsError=true -o /tmp/ising_lean/IsingNickelRamanujanCyclotomic1445.olean \
  lean/IsingNickelRamanujanCyclotomic1445.lean
LEAN_PATH="/tmp/ising_lean:$(lean --print-libdir)" \
  leanchecker --fresh IsingNickelRamanujanCyclotomic1445
```

### Independent Python Numerical Audits
Requires Python 3.10+ with `numpy`, `mpmath`, and `sympy`:

```bash
# 1. Exact 4th-order Taylor-jet quadrature of raw X_3((1-eps)*e^{2pi i/3}) -> A_3 (1.8e-6 rel err)
python3 -B -W error verification/a3_jet_verify.py

# 2. Lemma 3 two-scale collar, closed-torus homotopy (1.16M+ configs), and 55-digit Q1/Q2 amplitudes
python3 -B -W error verification/lemma3_hostile_audit.py

# 3. Main paper independent checks (bordered determinant, amplitudes, non-Nickel root moduli)
python3 -B -W error verification/main_audit/det_check.py
python3 -B -W error verification/main_audit/amp_check.py
python3 -B -W error verification/main_audit/roots.py

# 4. Companion paper independent referee audit (X_2 torus integral to 1e-51, Table 2, Landen, Conway-Jones n<=90)
python3 -B -W error verification/companion_referee_audit.py
```

---

## License
Code and Lean certificates are released under the MIT License (`LICENSE`). Manuscripts are © 2026 Jouni Helminen.
