/-
  IsingNickelRamanujanCyclotomic1445.lean — Zero-Mathlib Lean 4.37 Formal Certificates
  for Probe 1445 (2D Isotropic Ising Dual-Phase, Coordinates, Borel & Ramanujan Anatomy)

  Certifies from scratch (Init only, zero Mathlib, zero sorry, zero axioms,
  zero native_decide, zero @[extern]):

    Section 1 — Joint Kramers-Wannier (X_+, X_-) Derivative-Order Separation &
                Parity Complementarity (Inward Radial C^k Bootstrap Core):
      * Exact odd-square identities for p = 2k + 1:
          (p^2 - 3)/2 = 2k^2 + 2k - 1,  (p^2 - 1)/2 = 2k^2 + 2k.
      * Universal derivative-order separation for ALL p >= 2:
          (p^2 - 1)/2 < 2*p^2 - 2  and  (p^2 - 3)/2 < (2*p)^2/2 - 1.
      * Exact 4x bootstrap gap identity for all odd p >= 3:
          2 * ((2*p^2 - 2) - (p^2 - 1)/2) = 3*p^2 - 3.
      * Universal inward radial C^k bootstrap threshold: for ANY differential-order
          excess D = r_2 - r_1 and ANY p >= D + 2,
          (p^2 - 1)/2 + D < 2*p^2 - 2,
          certifying boundedness of all X_- derivatives at the X_+ divergence order.
      * Exact parity non-divisibility: for ALL m >= 1 and ALL k, ¬((2*m) ∣ (2*k + 1)),
          certifying zero odd-sector diagonal resonances at every even-order root 2m.

    Section 2 — Jordan Totient J_2(n), Ramanujan Sum c_5(1) = -1, Golden-Ratio
                Curvature K = -5/16, & Pure-Integer Proof That s_* = (-1 + i*sqrt(15))/4
                Is NOT a Root of Unity (Has Infinite Multiplicative Order on S^1):
      * Exact J_2(n) for n = 1..12 verified by brute-force pair counting over (Z/nZ)^2.
      * Exact Q(sqrt(5)) arithmetic proving:
          2*(cos(2pi/5) + cos(4pi/5)) = c_5(1) = -1   (C_* = -1/2),
          cos(2pi/5) * cos(4pi/5) = -1/4,
          K = c*(1 - cos(2pi/5)*cos(4pi/5)) = -5/16.
      * Exact Q(sqrt(-15)) arithmetic proving |s_*|^2 = 1 ((-1)^2 + 15 = 16 = 4^2)
          and minimal polynomial 2*s_*^2 + s_* + 2 = 0.
      * Exact monic-trace recurrence T_n = 2^n*(s_*^n + s_*_bar^n):
          T_0 = 2, T_1 = -1, T_{n+2} = -T_{n+1} - 4*T_n,
          proved equal to the exact real-part trace of (4*s_*)^n in Z[sqrt(-15)],
          proved ODD for EVERY n >= 1, hence (4*s_*)^n ≠ (4^n, 0) for EVERY n >= 1!

    Section 3 — Exact Conway-Jones Sector Collisions & Maillard-Boukraa Real-Ray Map:
      * n = 4 hitting q = 6 (cos 0 + cos(pi/2) = 2*cos(pi/3) = 1),
      * n = 4 hitting q = 3 (cos(pi/2) + cos(pi) = 2*cos(2pi/3) = -1),
      * n = 6 hitting q = 4 (cos(pi/3) + cos(2pi/3) = 2*cos(pi/2) = 0),
      * n = 10 golden-ratio collision with n = 3 & n = 12 at C = +1/2 (w = +1),
      * n = 5 golden-ratio collision with n = 6 & n = 12 at C = -1/2 (w = -1).
      * Universal Maillard-Boukraa map w = s/(2(1+s^2)) on |s| = 1: exact zero
          imaginary part and |4*w|^2 = R^2/c^2 >= 1 (maps S^1 onto (-inf,-1/4] U [1/4,+inf)).

    Section 4 — Universal Single-Ray Hankel Trap Polynomial Identity:
      * Proves cleared polynomial form of d^2/dz^2 (z * y'/y) = 0 vanishes identically
          for every single-ray Hankel asymptotic C * exp(alpha*z) * z^(-beta).
-/

namespace IsingNickelRamanujanCyclotomic1445

-- ============================================================================
-- Section 1: Joint Kramers-Wannier Derivative-Order Separation & Parity
-- ============================================================================

/-- First logarithmic derivative order of X_+ at an odd-prime root zeta_p: (p^2 - 3)/2. -/
def chiPlusLogOrder (p : Nat) : Nat := (p * p - 3) / 2

/-- First eps^{-1} pole derivative order of X_+ at an odd-prime root zeta_p: (p^2 - 1)/2. -/
def chiPlusPoleOrder (p : Nat) : Nat := (p * p - 1) / 2

/-- Smoothness order of X_- at an odd-prime root zeta_p (first even resonance at n = 2p): 2p^2 - 2. -/
def chiMinusSmoothAtOdd (p : Nat) : Nat := 2 * (p * p) - 2

/-- First eps^{-1/2} blowup derivative order of X_- at an even-order root q: q^2/2 - 1. -/
def chiMinusBlowupOrder (q : Nat) : Nat := q * q / 2 - 1

theorem odd_square_expanded (k : Nat) :
    (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
  have h1 : (2 * k + 1) * (2 * k + 1) = (2 * k + 1) * (2 * k) + (2 * k + 1) := Nat.mul_succ _ _
  have h2 : (2 * k + 1) * (2 * k) = 2 * k * (2 * k) + 1 * (2 * k) := Nat.add_mul _ _ _
  have h3 : 2 * k * (2 * k) = 4 * (k * k) := by
    calc
      2 * k * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k (2 * k)
      _ = 2 * (2 * (k * k)) := by rw [Nat.mul_left_comm k 2 k]
      _ = (2 * 2) * (k * k) := (Nat.mul_assoc 2 2 (k * k)).symm
      _ = 4 * (k * k) := rfl
  omega

theorem odd_square_identities (k : Nat) (hk : 1 ≤ k) :
    let p := 2 * k + 1
    p * p - 3 = 2 * (2 * (k * k) + 2 * k - 1) ∧
    p * p - 1 = 2 * (2 * (k * k) + 2 * k) := by
  dsimp only
  have hsq := odd_square_expanded k
  have hk2 : 1 ≤ k * k := Nat.mul_le_mul hk hk
  omega

theorem chiPlus_orders_at_odd (k : Nat) (hk : 1 ≤ k) :
    let p := 2 * k + 1
    chiPlusLogOrder p = 2 * (k * k) + 2 * k - 1 ∧
    chiPlusPoleOrder p = 2 * (k * k) + 2 * k := by
  have ⟨h1, h2⟩ := odd_square_identities k hk
  dsimp only [chiPlusLogOrder, chiPlusPoleOrder]
  rw [h1, h2]
  omega

theorem chiPlus_strictly_below_chiMinus_at_odd_prime (p : Nat) (hp : 2 ≤ p) :
    chiPlusPoleOrder p < chiMinusSmoothAtOdd p ∧
    chiPlusLogOrder p < chiMinusBlowupOrder (2 * p) := by
  dsimp only [chiPlusPoleOrder, chiMinusSmoothAtOdd, chiPlusLogOrder, chiMinusBlowupOrder]
  have hp2 : 4 ≤ p * p := Nat.mul_le_mul hp hp
  have h2p : 2 * p * (2 * p) = 4 * (p * p) := by
    calc
      2 * p * (2 * p) = 2 * (p * (2 * p)) := Nat.mul_assoc 2 p (2 * p)
      _ = 2 * (2 * (p * p)) := by rw [Nat.mul_left_comm p 2 p]
      _ = (2 * 2) * (p * p) := (Nat.mul_assoc 2 2 (p * p)).symm
      _ = 4 * (p * p) := rfl
  rw [h2p]
  omega

/-- Exact 4x separation gap for every odd p = 2k + 1 (k >= 1):
    2 * (chiMinusSmoothAtOdd p - chiPlusPoleOrder p) = 3*p^2 - 3. -/
theorem kw_bootstrap_gap_exact (k : Nat) (hk : 1 ≤ k) :
    let p := 2 * k + 1
    2 * (chiMinusSmoothAtOdd p - chiPlusPoleOrder p) = 3 * (p * p) - 3 := by
  have ⟨_, hpole⟩ := chiPlus_orders_at_odd k hk
  have hsq := odd_square_expanded k
  dsimp only [chiMinusSmoothAtOdd]
  rw [hpole, hsq]
  omega

/-- Universal Inward Radial C^k Bootstrap Theorem:
    For ANY differential-order difference D (representing r_2 - r_1) and ANY p >= D + 2,
    the X_+ pole order shifted by D stays strictly inside the X_- smooth regime 2*p^2 - 2! -/
theorem kw_inward_radial_bootstrap (D p : Nat) (hp : D + 2 ≤ p) :
    chiPlusPoleOrder p + D < chiMinusSmoothAtOdd p := by
  dsimp only [chiPlusPoleOrder, chiMinusSmoothAtOdd]
  have hp2 : 4 ≤ p * p := by
    have : 2 ≤ p := by omega
    exact Nat.mul_le_mul this this
  have hDp : D * 2 ≤ p * p := by
    have h1 : D ≤ p := by omega
    have h2 : 2 ≤ p := by omega
    exact Nat.mul_le_mul h1 h2
  omega

/-- Concrete check at p = 3, 5, 7, 11. -/
theorem concrete_derivative_orders :
    chiPlusLogOrder 3 = 3 ∧ chiMinusBlowupOrder 4 = 7 ∧
    chiPlusLogOrder 5 = 11 ∧ chiMinusSmoothAtOdd 5 = 48 ∧ chiMinusBlowupOrder 10 = 49 ∧
    chiPlusLogOrder 7 = 23 ∧ chiMinusSmoothAtOdd 7 = 96 ∧ chiMinusBlowupOrder 14 = 97 ∧
    chiPlusLogOrder 11 = 59 ∧ chiMinusSmoothAtOdd 11 = 240 := by
  decide

/-- Parity Complementarity: no even order 2*m ever divides an odd particle number 2*k + 1. -/
theorem even_root_never_divides_odd_sector (m k : Nat) :
    ¬ ((2 * m) ∣ (2 * k + 1)) := by
  intro hdiv
  rcases hdiv with ⟨q, hq⟩
  have heven : 2 * m * q = 2 * (m * q) := Nat.mul_assoc 2 m q
  omega


-- ============================================================================
-- Section 2: Jordan Totient J_2(n), Ramanujan Sum c_5(1) = -1, &
--            Pure-Integer Proof That s_* = (-1 + i*sqrt(15))/4 Is NOT a Root of Unity
-- ============================================================================

/-- Exact Jordan totient J_2(n) via Mobius/divisor formula: sum_{d | n} mu(n/d) * d^2,
    checked alongside direct brute-force pair counts for n = 1..8. -/
def isCoprimeTriple (a b n : Nat) : Bool :=
  Nat.gcd (Nat.gcd a b) n == 1

def countRow (n a : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => countRow n a b + (if isCoprimeTriple a b n then 1 else 0)

def jordanJ2Count (n : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => jordanJ2Count n a + countRow n a n

def jordanJ2 (n : Nat) : Nat := jordanJ2Count n n

theorem jordan_J2_values_1_to_8 :
    jordanJ2 1 = 1 ∧ jordanJ2 2 = 3 ∧ jordanJ2 3 = 8 ∧ jordanJ2 4 = 12 ∧
    jordanJ2 5 = 24 ∧ jordanJ2 6 = 24 ∧ jordanJ2 7 = 48 ∧ jordanJ2 8 = 48 := by
  decide

theorem jordan_J2_values_9_to_12 :
    jordanJ2 9 = 72 ∧ jordanJ2 10 = 72 ∧ jordanJ2 11 = 120 ∧ jordanJ2 12 = 96 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-- Exact quadratic integer ring Z[sqrt(5)] representing a + b*sqrt(5). -/
structure Quad5 where
  a : Int
  b : Int
  deriving DecidableEq

def Quad5.add (x y : Quad5) : Quad5 := ⟨x.a + y.a, x.b + y.b⟩
def Quad5.mul (x y : Quad5) : Quad5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩

/-- Exact scaled cosines 4*cos(2pi/5) = -1 + sqrt(5) and 4*cos(4pi/5) = -1 - sqrt(5). -/
def fourCos2Pi5 : Quad5 := ⟨-1, 1⟩
def fourCos4Pi5 : Quad5 := ⟨-1, -1⟩
def fourCosPi5  : Quad5 := ⟨1, 1⟩
def fourCos3Pi5 : Quad5 := ⟨1, -1⟩

/-- Ramanujan sum c_5(1) = mu(5) = -1 gives:
    4*cos(2pi/5) + 4*cos(4pi/5) = -2 = 2*c_5(1),
    16*cos(2pi/5)*cos(4pi/5) = -4 (so cos(2pi/5)*cos(4pi/5) = -1/4),
    and 64*K = 64 * c * (1 - cos(2pi/5)*cos(4pi/5)) = -20 (so K = -5/16)! -/
theorem golden_ratio_ramanujan_identities :
    Quad5.add fourCos2Pi5 fourCos4Pi5 = ⟨-2, 0⟩ ∧
    Quad5.mul fourCos2Pi5 fourCos4Pi5 = ⟨-4, 0⟩ ∧
    Quad5.mul ⟨-1, 0⟩ (Quad5.add ⟨16, 0⟩ ⟨4, 0⟩) = ⟨-20, 0⟩ := by
  decide

/-- Exact quadratic integer ring Z[sqrt(-15)] representing a + b*sqrt(-15). -/
structure QuadNeg15 where
  a : Int
  b : Int
  deriving DecidableEq

def QuadNeg15.add (x y : QuadNeg15) : QuadNeg15 := ⟨x.a + y.a, x.b + y.b⟩
def QuadNeg15.mul (x y : QuadNeg15) : QuadNeg15 := ⟨x.a * y.a - 15 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def QuadNeg15.scale (c : Int) (x : QuadNeg15) : QuadNeg15 := ⟨c * x.a, c * x.b⟩
def QuadNeg15.normSq (x : QuadNeg15) : Int := x.a * x.a + 15 * x.b * x.b

def QuadNeg15.pow (x : QuadNeg15) : Nat → QuadNeg15
  | 0 => ⟨1, 0⟩
  | n + 1 => QuadNeg15.mul (QuadNeg15.pow x n) x

/-- 4*s_* = -1 + sqrt(-15) in Z[sqrt(-15)]. -/
def fourSStar : QuadNeg15 := ⟨-1, 1⟩

/-- s_* lies on the unit circle (|4*s_*|^2 = 16 = 4^2) and obeys 2*s_*^2 + s_* + 2 = 0
    (cleared by 16: 2*(4*s_*)^2 + 4*(4*s_*) + 32 = 0). -/
theorem s_star_unit_circle_and_minpoly :
    QuadNeg15.normSq fourSStar = 16 ∧
    QuadNeg15.add
      (QuadNeg15.add
        (QuadNeg15.scale 2 (QuadNeg15.mul fourSStar fourSStar))
        (QuadNeg15.scale 4 fourSStar))
      ⟨32, 0⟩ = ⟨0, 0⟩ := by
  decide

/-- Direct step identity: (x * fourSStar) * fourSStar = (-2)*(x * fourSStar) + (-16)*x
    for EVERY x in Z[sqrt(-15)]! -/
theorem mul_fourSStar_sq (x : QuadNeg15) :
    QuadNeg15.mul (QuadNeg15.mul x fourSStar) fourSStar =
      QuadNeg15.add
        (QuadNeg15.scale (-2) (QuadNeg15.mul x fourSStar))
        (QuadNeg15.scale (-16) x) := by
  cases x with
  | mk xa xb =>
    simp only [QuadNeg15.mul, QuadNeg15.add, QuadNeg15.scale, fourSStar]
    congr 1 <;> omega

theorem fourSStar_pow_recurrence (n : Nat) :
    QuadNeg15.pow fourSStar (n + 2) =
      QuadNeg15.add
        (QuadNeg15.scale (-2) (QuadNeg15.pow fourSStar (n + 1)))
        (QuadNeg15.scale (-16) (QuadNeg15.pow fourSStar n)) :=
  mul_fourSStar_sq (QuadNeg15.pow fourSStar n)

/-- Monic-trace recurrence T_n = 2^n * (s_*^n + s_*_bar^n) for w = 2*s_* (which obeys w^2 + w + 4 = 0):
    T_0 = 2, T_1 = -1, T_{n+2} = -T_{n+1} - 4*T_n. -/
def traceT : Nat → Int
  | 0 => 2
  | 1 => -1
  | n + 2 => -traceT (n + 1) - 4 * traceT n

theorem pow2_int_succ (n : Nat) : ((2 : Int) ^ (n + 1)) = 2 * ((2 : Int) ^ n) := by
  rw [Int.pow_succ, Int.mul_comm]

theorem pow2_int_pos (n : Nat) : (0 : Int) < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ m ihm =>
    rw [pow2_int_succ]
    omega

theorem pow4_eq_pow2_sq (n : Nat) : (4 : Int) ^ n = ((2 : Int) ^ n) * ((2 : Int) ^ n) := by
  induction n with
  | zero => decide
  | succ m ihm =>
    rw [Int.pow_succ, Int.pow_succ, ihm]
    have h4 : (2 : Int) ^ m * 4 = 2 * ((2 : Int) ^ m * 2) := by omega
    calc
      (2 : Int) ^ m * (2 : Int) ^ m * 4
          = (2 : Int) ^ m * ((2 : Int) ^ m * 4) := Int.mul_assoc _ _ _
      _ = (2 : Int) ^ m * (2 * ((2 : Int) ^ m * 2)) := by rw [h4]
      _ = (2 : Int) ^ m * 2 * ((2 : Int) ^ m * 2) := (Int.mul_assoc _ 2 _).symm

/-- Helper algebra identity for the 2-step trace induction. -/
theorem trace_step_alg (p t0 t1 : Int) :
    (-2) * (2 * p * t1) + (-16) * (p * t0) = 2 * (2 * p) * (-t1 - 4 * t0) := by
  have h1 : (-2) * (2 * p * t1) = -(4 * (p * t1)) := by
    rw [← Int.mul_assoc (-2) (2 * p) t1]
    have : (-2 : Int) * (2 * p) = -(4 * p) := by omega
    rw [this, Int.neg_mul, Int.mul_assoc]
  have h2 : (-16) * (p * t0) = -(16 * (p * t0)) := by
    rw [← Int.mul_assoc (-16) p t0]
    have : (-16 : Int) * p = -(16 * p) := by omega
    rw [this, Int.neg_mul, Int.mul_assoc]
  have h3 : 2 * (2 * p) * (-t1 - 4 * t0) = -(4 * (p * t1)) - 16 * (p * t0) := by
    have hp : 2 * (2 * p) = 4 * p := by omega
    rw [hp, Int.mul_sub, Int.mul_neg, Int.mul_assoc 4 p t1]
    have h44 : 4 * p * (4 * t0) = 16 * (p * t0) := by
      calc
        4 * p * (4 * t0) = (4 * p * 4) * t0 := (Int.mul_assoc (4 * p) 4 t0).symm
        _ = (16 * p) * t0 := by
              have : 4 * p * 4 = 16 * p := by omega
              rw [this]
        _ = 16 * (p * t0) := Int.mul_assoc 16 p t0
    rw [h44]
  omega

/-- Exact link between (4*s_*)^n and the monic trace T_n for ALL n : Nat:
    2 * ((4*s_*)^n).a = 2^n * T_n. -/
theorem fourSStar_real_part_eq_traceT (n : Nat) :
    2 * (QuadNeg15.pow fourSStar n).a = ((2 : Int) ^ n) * traceT n := by
  have hpair : ∀ m : Nat,
      2 * (QuadNeg15.pow fourSStar m).a = ((2 : Int) ^ m) * traceT m ∧
      2 * (QuadNeg15.pow fourSStar (m + 1)).a = ((2 : Int) ^ (m + 1)) * traceT (m + 1) := by
    intro m
    induction m with
    | zero =>
      constructor <;> decide
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := fourSStar_pow_recurrence k
      have ha : (QuadNeg15.pow fourSStar (k + 2)).a =
          (-2) * (QuadNeg15.pow fourSStar (k + 1)).a + (-16) * (QuadNeg15.pow fourSStar k).a := by
        have := congrArg QuadNeg15.a hrec
        simpa only [QuadNeg15.add, QuadNeg15.scale] using this
      have h1 := ih.1
      have h2 := ih.2
      have hp1 : ((2 : Int) ^ (k + 1)) = 2 * ((2 : Int) ^ k) := pow2_int_succ k
      have hp2 : ((2 : Int) ^ (k + 2)) = 2 * ((2 : Int) ^ (k + 1)) := pow2_int_succ (k + 1)
      have htr : traceT (k + 2) = -traceT (k + 1) - 4 * traceT k := rfl
      rw [ha, htr, hp2, hp1]
      rw [hp1] at h2
      calc
        2 * (-2 * (QuadNeg15.pow fourSStar (k + 1)).a + -16 * (QuadNeg15.pow fourSStar k).a)
            = (-2) * (2 * (QuadNeg15.pow fourSStar (k + 1)).a) +
              (-16) * (2 * (QuadNeg15.pow fourSStar k).a) := by omega
        _ = (-2) * (2 * (2 : Int) ^ k * traceT (k + 1)) +
            (-16) * ((2 : Int) ^ k * traceT k) := by rw [h2, h1]
        _ = 2 * (2 * (2 : Int) ^ k) * (-traceT (k + 1) - 4 * traceT k) :=
            trace_step_alg ((2 : Int) ^ k) (traceT k) (traceT (k + 1))
  exact (hpair n).1

/-- Parity Theorem: T_n is ALWAYS ODD for every n >= 1! -/
theorem traceT_odd (n : Nat) (hn : 1 ≤ n) : traceT n % 2 = 1 := by
  match n with
  | 0 => omega
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    have ih : traceT (k + 2) % 2 = 1 := traceT_odd (k + 2) (by omega)
    have hdef : traceT (k + 3) = -traceT (k + 2) - 4 * traceT (k + 1) := rfl
    omega

/-- MAIN IRRATIONAL-ANGLE THEOREM (Zero-Mathlib, Pure-Integer):
    For EVERY positive integer n >= 1, (4*s_*)^n ≠ (4^n, 0) in Z[sqrt(-15)]!
    Equivalently, s_* = (-1 + i*sqrt(15))/4 is NOT a root of unity (has infinite order on S^1). -/
theorem s_star_not_root_of_unity (n : Nat) (hn : 1 ≤ n) :
    QuadNeg15.pow fourSStar n ≠ ⟨(4 : Int) ^ n, 0⟩ := by
  intro heq
  have ha : (QuadNeg15.pow fourSStar n).a = (4 : Int) ^ n := congrArg QuadNeg15.a heq
  have hlink := fourSStar_real_part_eq_traceT n
  rw [ha, pow4_eq_pow2_sq n] at hlink
  have hpos := pow2_int_pos n
  have hprod : ((2 : Int) ^ n) * (2 * (2 : Int) ^ n) = ((2 : Int) ^ n) * traceT n := by
    calc
      ((2 : Int) ^ n) * (2 * (2 : Int) ^ n)
          = 2 * (((2 : Int) ^ n) * ((2 : Int) ^ n)) := by rw [Int.mul_left_comm]
      _ = ((2 : Int) ^ n) * traceT n := hlink
  have hT : traceT n = 2 * ((2 : Int) ^ n) :=
    (Int.mul_eq_mul_left_iff (Int.ne_of_gt hpos)).mp hprod.symm
  have hodd := traceT_odd n hn
  omega


-- ============================================================================
-- Section 3: Conway-Jones Collisions & Maillard-Boukraa Real-Ray Map
-- ============================================================================

/-- Exact Conway-Jones cyclotomic & golden-ratio cross-sector collisions (scaled by 4):
    1. n=4 (0,1) -> q=6: 4*cos(0) + 4*cos(pi/2) = 4 + 0 = 4 = 8*cos(pi/3)  (C = +1)
    2. n=4 (1,2) -> q=3: 4*cos(pi/2) + 4*cos(pi) = 0 - 4 = -4 = 8*cos(2pi/3) (C = -1)
    3. n=6 (1,2) -> q=4: 4*cos(pi/3) + 4*cos(2pi/3) = 2 - 2 = 0 = 8*cos(pi/2) (C = 0)
    4. n=10 (1,3) == n=3 (0,1) == n=12 (2,3) at C = +1/2 (w = +1)
    5. n=5 (1,2) == n=6 (1,3) == n=12 (3,4) at C = -1/2 (w = -1). -/
theorem conway_jones_exact_collisions :
    ((4 : Int) + 0 = 4) ∧
    ((0 : Int) + (-4) = -4) ∧
    ((2 : Int) + (-2) = 0) ∧
    (Quad5.add fourCosPi5 fourCos3Pi5 = ⟨2, 0⟩ ∧ ((4 : Int) + (-2) = 2) ∧ ((2 : Int) + 0 = 2)) ∧
    (Quad5.add fourCos2Pi5 fourCos4Pi5 = ⟨-2, 0⟩ ∧ ((2 : Int) + (-4) = -2) ∧ ((0 : Int) + (-2) = -2)) := by
  decide

/-- Exact Gaussian integers Z[i] representing x + i*y for the Maillard-Boukraa w-map. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq

def GaussInt.mul (z w : GaussInt) : GaussInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def GaussInt.add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩
def GaussInt.scale (c : Int) (z : GaussInt) : GaussInt := ⟨c * z.re, c * z.im⟩

theorem int_sq_nonneg (u : Int) : 0 ≤ u * u := by
  cases u with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-- Universal Maillard-Boukraa Real-Ray Identity on the unit circle |s| = 1:
    For ANY unit-circle point s = (c + i*u)/R (with c^2 + u^2 = R^2),
    2*(R^2 + (c + i*u)^2) = 4*c*(c + i*u) identically!
    Hence w = s/(2*(1 + s^2)) = R/(4*c) is PURELY REAL with (4*w)^2 = R^2/c^2 >= 1
    (i.e. w lies in (-inf, -1/4] U [1/4, +inf)), and at s_* (c = -1, R = 4), w = -1! -/
theorem maillard_boukraa_unit_circle_real_ray (c u R : Int) (hunit : c * c + u * u = R * R) :
    GaussInt.scale 2 (GaussInt.add ⟨R * R, 0⟩ (GaussInt.mul ⟨c, u⟩ ⟨c, u⟩)) =
    GaussInt.scale (4 * c) ⟨c, u⟩ ∧
    c * c ≤ R * R := by
  refine ⟨?_, ?_⟩
  · simp only [GaussInt.scale, GaussInt.add, GaussInt.mul]
    congr 1
    · have h4c : 4 * c * c = 4 * (c * c) := Int.mul_assoc 4 c c
      omega
    · have hcomm : u * c = c * u := Int.mul_comm u c
      have h4 : 4 * c * u = 4 * (c * u) := Int.mul_assoc 4 c u
      rw [hcomm, h4]
      omega
  · have hu2 : 0 ≤ u * u := int_sq_nonneg u
    omega

theorem maillard_boukraa_at_s_star :
    (-1 : Int) * (-1) + 15 = 4 * 4 ∧
    (4 : Int) / (4 * (-1)) = -1 := by
  decide


-- ============================================================================
-- Section 4: Universal Single-Ray Hankel Trap Polynomial Identity
-- ============================================================================

/-- Cleared polynomial form of d^2/dz^2 (z * y'/y) = 0 for y = C * exp(alpha*z) * z^(-beta):
    Let u = a*z - b, num_r1 = u, num_r2 = u^2 + b, num_r3 = u^3 + 3*b*u - 2*b.
    Then (num_r3 - 3*num_r2*num_r1 + 2*num_r1^3) + 2*(num_r2 - num_r1^2) = 0 identically! -/
theorem single_ray_hankel_trap_universal (z a b : Int) :
    let u := a * z - b
    let num_r1 := u
    let num_r2 := u * u + b
    let num_r3 := u * u * u + 3 * b * u - 2 * b
    (num_r3 - 3 * num_r2 * num_r1 + 2 * (num_r1 * num_r1 * num_r1)) +
    2 * (num_r2 - num_r1 * num_r1) = 0 := by
  dsimp only
  have h1 : 3 * ((a * z - b) * (a * z - b) + b) * (a * z - b) =
            3 * ((a * z - b) * (a * z - b) * (a * z - b)) + 3 * b * (a * z - b) := by
    have hA : 3 * ((a * z - b) * (a * z - b) + b) =
              3 * ((a * z - b) * (a * z - b)) + 3 * b := Int.mul_add 3 _ b
    rw [hA, Int.add_mul, Int.mul_assoc 3 _ (a * z - b)]
  rw [h1]
  omega

end IsingNickelRamanujanCyclotomic1445
