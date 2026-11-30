import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Gear Cyclic Calculus & Origin Flush (Lean 4.35 Port)

Ported from `PrincipiaDiscreta` (`Ch3_CyclicDerivative`, `Ch3_CoIntegral`, `Ch1_OriginFlush`).
Provides:
1. Discrete cyclic difference (`cdiff`, `cdiffU`, `ringDiff`) and weighted co-sum (`coSumU`, `coSum`),
   with the Discrete Fundamental Theorems (`cdiffU_coSumU`, `coSumU_cdiffU`, `coSum_cdiff`) and
   geometric sum identities (`mul_coSum_geom`, `coSum_geom_Ioc_eq_div`, `norm_coSum_geom_unitCircle_le`).
2. Chain co-integral and discrete integration by parts (`chainCoInt`, `chainCoInt_add_symm`).
3. Origin round-trip flush (`OriginFlush`, `AddFlush`) and finite-mean flush cancellation
   (`sum_sub_const_eq_of_eq_add`).
4. Discrete positive-part prime-weight truncation identity (`gear_posPart_diff_sum`).

Zero custom axioms; zero `sorry`.
-/

noncomputable section

namespace Gear.CyclicCalculus

open scoped BigOperators
open Finset

/-! ## 1. Cyclic Difference (`cdiff`, `cdiffU`, `ringDiff`) -/

section RingOps

variable {R : Type*} [CommRing R]

/-- Forward cyclic difference `(\circledcirc f)(n) = f(n + 1) - f(n)`. -/
def cdiff (f : ℕ → R) (n : ℕ) : R :=
  f (n + 1) - f n

/-- Weighted `u`-cyclic difference `(\circledcirc_u f)(n) = f(n + 1) - u · f(n)`. -/
def cdiffU (u : R) (f : ℕ → R) (n : ℕ) : R :=
  f (n + 1) - u * f n

theorem cdiffU_one (f : ℕ → R) (n : ℕ) : cdiffU (1 : R) f n = cdiff f n := by
  simp [cdiffU, cdiff]

theorem cdiff_const (c : R) (n : ℕ) : cdiff (fun _ => c) n = 0 := by
  simp [cdiff]

theorem cdiff_add (f g : ℕ → R) (n : ℕ) :
    cdiff (fun k => f k + g k) n = cdiff f n + cdiff g n := by
  unfold cdiff; ring

theorem cdiff_sub (f g : ℕ → R) (n : ℕ) :
    cdiff (fun k => f k - g k) n = cdiff f n - cdiff g n := by
  unfold cdiff; ring

theorem cdiff_const_mul (c : R) (f : ℕ → R) (n : ℕ) :
    cdiff (fun k => c * f k) n = c * cdiff f n := by
  unfold cdiff; ring

theorem cdiff_mul_left (f g : ℕ → R) (n : ℕ) :
    cdiff (fun k => f k * g k) n = f (n + 1) * cdiff g n + g n * cdiff f n := by
  unfold cdiff; ring

theorem cdiff_mul_right (f g : ℕ → R) (n : ℕ) :
    cdiff (fun k => f k * g k) n = f n * cdiff g n + g (n + 1) * cdiff f n := by
  unfold cdiff; ring

/-- Cyclic difference of a geometric sequence: `\circledcirc(r^n) = (r - 1) r^n`. -/
theorem cdiff_geom (r : R) (n : ℕ) :
    cdiff (fun k => r ^ k) n = (r - 1) * r ^ n := by
  unfold cdiff; dsimp only; rw [pow_succ]; ring

/-- `u`-cyclic difference of a geometric sequence: `\circledcirc_u(r^n) = (r - u) r^n`. -/
theorem cdiffU_geom (u r : R) (n : ℕ) :
    cdiffU u (fun k => r ^ k) n = (r - u) * r ^ n := by
  unfold cdiffU; dsimp only; rw [pow_succ]; ring

/-- Eigenmode annihilation: `\circledcirc_u(u^n) = 0`. -/
theorem cdiffU_geom_self (u : R) (n : ℕ) :
    cdiffU u (fun k => u ^ k) n = 0 := by
  rw [cdiffU_geom, sub_self, zero_mul]

/-- Cyclic difference on the closed gear ring `ZMod N`. -/
def ringDiff {N : ℕ} (f : ZMod N → R) (i : ZMod N) : R :=
  f (i + 1) - f i

/-- Closed-ring conservation law: the sum of `ringDiff` over `ZMod N` vanishes identically. -/
theorem sum_ringDiff_eq_zero {N : ℕ} [NeZero N] (f : ZMod N → R) :
    ∑ i : ZMod N, ringDiff f i = 0 := by
  unfold ringDiff
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ i : ZMod N, f (i + 1) = ∑ i : ZMod N, f i :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ (fun _ => rfl)
  rw [hshift, sub_self]

/-! ## 2. Weighted Co-Integral (`coSumU`, `coSum`) & Discrete FTC -/

/-- Weighted co-sum `S_u[g](n) = ∑_{k=0}^{n-1} u^{n-1-k} g(k)`. -/
def coSumU (u : R) (g : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range n, u ^ (n - 1 - k) * g k

/-- Plain cyclic co-sum `S[g](n) = ∑_{k=0}^{n-1} g(k)`. -/
def coSum (g : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range n, g k

theorem coSumU_zero (u : R) (g : ℕ → R) : coSumU u g 0 = 0 := by
  simp [coSumU]

theorem coSumU_one (g : ℕ → R) (n : ℕ) : coSumU (1 : R) g n = coSum g n := by
  simp [coSumU, coSum]

theorem coSumU_succ (u : R) (g : ℕ → R) (n : ℕ) :
    coSumU u g (n + 1) = u * coSumU u g n + g n := by
  unfold coSumU
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hlt : k < n := Finset.mem_range.mp hk
  have hexp : n - k = (n - 1 - k) + 1 := by omega
  rw [hexp, pow_succ']
  ring

/-- Discrete FTC I: `\circledcirc_u (S_u[g])(n) = g(n)`. -/
theorem cdiffU_coSumU (u : R) (g : ℕ → R) (n : ℕ) :
    cdiffU u (coSumU u g) n = g n := by
  unfold cdiffU
  rw [coSumU_succ]
  ring

/-- Discrete FTC II: `S_u[\circledcirc_u f](n) = f(n) - u^n f(0)`. -/
theorem coSumU_cdiffU (u : R) (f : ℕ → R) (n : ℕ) :
    coSumU u (cdiffU u f) n = f n - u ^ n * f 0 := by
  induction n with
  | zero => simp [coSumU]
  | succ n ih =>
    rw [coSumU_succ, ih]
    unfold cdiffU
    rw [pow_succ']
    ring

/-- Telescoping cyclic FTC (`u = 1`): `S[\circledcirc f](n) = f(n) - f(0)`. -/
theorem coSum_cdiff (f : ℕ → R) (n : ℕ) :
    coSum (cdiff f) n = f n - f 0 := by
  have h := coSumU_cdiffU (1 : R) f n
  rw [coSumU_one, one_pow, one_mul] at h
  have hfn : cdiffU (1 : R) f = cdiff f := funext (cdiffU_one f)
  rwa [hfn] at h

/-- Unique solution of first-order cyclic recurrence `\circledcirc_u f = g`. -/
theorem eq_of_cdiffU_eq {u : R} {f g : ℕ → R} (h : ∀ k, cdiffU u f k = g k) (n : ℕ) :
    f n = u ^ n * f 0 + coSumU u g n := by
  have h1 : coSumU u g n = coSumU u (cdiffU u f) n := by
    unfold coSumU
    refine Finset.sum_congr rfl fun k _ => by rw [h k]
  rw [h1, coSumU_cdiffU]
  ring

/-- Geometric co-sum identity via `cdiff_geom` + `coSum_cdiff`: `(r - 1) S[r^·](n) = r^n - 1`. -/
theorem mul_coSum_geom (r : R) (n : ℕ) :
    (r - 1) * coSum (fun k => r ^ k) n = r ^ n - 1 := by
  have h := coSum_cdiff (fun k => r ^ k) n
  have h1 : coSum (cdiff (fun k => r ^ k)) n = (r - 1) * coSum (fun k => r ^ k) n := by
    unfold coSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => cdiff_geom r k
  rw [← h1, h, pow_zero]

end RingOps

section FieldOps

variable {F : Type*} [Field F]

/-- Seam midpoint `f^\star(n) = (f(n) + f(n + 1)) / 2`. -/
def mid (f : ℕ → F) (n : ℕ) : F :=
  (f n + f (n + 1)) / 2

theorem cdiff_mul_mid [CharZero F] (f g : ℕ → F) (n : ℕ) :
    cdiff (fun k => f k * g k) n = mid f n * cdiff g n + mid g n * cdiff f n := by
  unfold cdiff mid; ring

/-- `λ`-weighted chain co-integral `\mathcal{O}_\lambda^{[X]} Y`. -/
def chainCoInt (lam : F) (X Y : ℕ → F) (N : ℕ) : F :=
  ∑ k ∈ range N, ((1 - lam) * Y k + lam * Y (k + 1)) * cdiff X k

/-- Discrete integration by parts (Abel summation) along an open chain. -/
theorem chainCoInt_add_symm (lam : F) (X Y : ℕ → F) (N : ℕ) :
    chainCoInt lam X Y N + chainCoInt (1 - lam) Y X N = X N * Y N - X 0 * Y 0 := by
  have htel := coSum_cdiff (fun k => X k * Y k) N
  rw [← htel]
  unfold chainCoInt coSum cdiff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Closed-form geometric sum over `Ioc 0 N` via Gear cyclic FTC (`mul_coSum_geom`). -/
theorem coSum_geom_Ioc_eq_div {r : F} (hr : r ≠ 1) (N : ℕ) :
    ∑ k ∈ Ioc 0 N, r ^ k = r * (r ^ N - 1) / (r - 1) := by
  have hshift : ∑ k ∈ Ioc 0 N, r ^ k = r * coSum (fun k => r ^ k) N := by
    unfold coSum
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Ioc] at ha hb
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
  rw [hshift, mul_div_assoc]
  congr 1
  rw [eq_div_iff (sub_ne_zero.mpr hr), mul_comm]
  exact mul_coSum_geom r N

end FieldOps

/-! ## 3. Unit-Circle Geometric Co-Sum Bound (Polya–Vinogradov Kernel) -/

/-- Chord lower bound on the unit circle: for `0 < x < 1`,
`4 x (1 - x) ≤ ‖exp(2π i x) - 1‖`. -/
theorem chord_lower_bound_unitCircle {x : ℝ} (hx0 : 0 < x) (hx1 : 0 < 1 - x) :
    2 * (2 * x * (1 - x)) ≤ ‖Complex.exp (2 * Real.pi * Complex.I * x) - 1‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * x) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
    have hmul : (2 * Real.pi * Complex.I * x : ℂ) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [hmul, Complex.norm_exp_I_mul_ofReal_sub_one]
    have harg : 2 * Real.pi * x / 2 = Real.pi * x := by ring
    rw [harg, Real.norm_eq_abs, abs_mul, abs_two, mul_comm]
  rw [hnorm]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  rw [abs_of_nonneg hsin_nonneg]
  have hhalf : Real.pi * x = 2 * (Real.pi / 2 * x) := by ring
  rw [hhalf, Real.sin_two_mul]
  have hsin : x ≤ Real.sin (Real.pi / 2 * x) :=
    Real.le_sin_mul hx0.le (by linarith)
  have hcos : 1 - x ≤ Real.cos (Real.pi / 2 * x) := by
    have hcompl : Real.cos (Real.pi / 2 * x) = Real.sin (Real.pi / 2 * (1 - x)) := by
      rw [← Real.sin_pi_div_two_sub]
      congr 1; ring
    rw [hcompl]
    exact Real.le_sin_mul hx1.le (by linarith)
  nlinarith

/-- Geometric co-sum bound for any nontrivial root of unity `z = exp(2π i x)` (`0 < x < 1`):
`‖∑_{1 ≤ k ≤ N} z^k‖ ≤ 1 / (2 x (1 - x))`, derived via Gear cyclic FTC (`coSum_geom_Ioc_eq_div`). -/
theorem norm_coSum_geom_unitCircle_le {x : ℝ} (hx0 : 0 < x) (hx1 : 0 < 1 - x) (N : ℕ) :
    ‖∑ k ∈ Ioc 0 N, Complex.exp (2 * Real.pi * Complex.I * x) ^ k‖ ≤ 1 / (2 * x * (1 - x)) := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * x) with hz_def
  have hchord : 2 * (2 * x * (1 - x)) ≤ ‖z - 1‖ := chord_lower_bound_unitCircle hx0 hx1
  have hz_ne : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hchord
    nlinarith
  have hz_norm : ‖z‖ = 1 := by
    have hmul : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show z = Complex.exp _ from rfl, hmul, Complex.norm_exp_ofReal_mul_I]
  rw [coSum_geom_Ioc_eq_div hz_ne N, norm_div, norm_mul, hz_norm, one_mul]
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  have hden_pos : 0 < 2 * (2 * x * (1 - x)) := by positivity
  calc ‖z ^ N - 1‖ / ‖z - 1‖
      ≤ 2 / (2 * (2 * x * (1 - x))) :=
        div_le_div₀ (by positivity) hnum hden_pos hchord
    _ = 1 / (2 * x * (1 - x)) := by field_simp [hx0.ne', hx1.ne']

/-! ## 4. Origin Flush (`OriginFlush`, `AddFlush`) & Main-Term Cancellation -/

/-- Origin round-trip flush `Φ = ι ∘ π` with `π ∘ ι = id` (ported from `Ch1_OriginFlush`). -/
structure OriginFlush (X O : Type*) where
  proj : X → O
  lift : O → X
  proj_lift : ∀ o, proj (lift o) = o

namespace OriginFlush

variable {X O : Type*} (F : OriginFlush X O)

/-- Round-trip flush `Φ = ι ∘ π`. -/
def flush (x : X) : X := F.lift (F.proj x)

/-- Law 1 (idempotence): `Φ ∘ Φ = Φ`. -/
theorem flush_flush (x : X) : F.flush (F.flush x) = F.flush x := by
  simp only [flush, F.proj_lift]

theorem proj_flush (x : X) : F.proj (F.flush x) = F.proj x := F.proj_lift _

theorem flush_lift (o : O) : F.flush (F.lift o) = F.lift o := by
  simp only [flush, F.proj_lift]

/-- Law 2 (fixed points = lifted image). -/
theorem flush_eq_self_iff (x : X) : F.flush x = x ↔ x ∈ Set.range F.lift := by
  constructor
  · intro h; exact ⟨F.proj x, h⟩
  · rintro ⟨o, rfl⟩; exact F.flush_lift o

section Residue

variable [AddCommGroup X]

/-- Residue operator `𝔯 = id - Φ`. -/
def residue (x : X) : X := x - F.flush x

/-- Law 2: vanishing residue iff fixed point of `Φ`. -/
theorem residue_eq_zero_iff (x : X) : F.residue x = 0 ↔ F.flush x = x := by
  rw [residue, sub_eq_zero, eq_comm]

/-- Law 3 (unique decomposition): `x = Φ x + 𝔯 x`. -/
theorem flush_add_residue (x : X) : F.flush x + F.residue x = x := by
  rw [residue, add_sub_cancel]

theorem residue_lift (o : O) : F.residue (F.lift o) = 0 := by
  rw [residue_eq_zero_iff, flush_lift]

end Residue

end OriginFlush

/-- Additive origin flush: `π` and `ι` are additive group homomorphisms. -/
structure AddFlush (X O : Type*) [AddCommGroup X] [AddCommGroup O] where
  proj : X →+ O
  lift : O →+ X
  proj_lift : ∀ o, proj (lift o) = o

namespace AddFlush

variable {X O : Type*} [AddCommGroup X] [AddCommGroup O] (F : AddFlush X O)

def toFlush : OriginFlush X O := ⟨F.proj, F.lift, F.proj_lift⟩

theorem proj_residue (x : X) : F.proj (F.toFlush.residue x) = 0 := by
  simp only [OriginFlush.residue, OriginFlush.flush, toFlush, map_sub, F.proj_lift, sub_self]

theorem residue_add (x y : X) :
    F.toFlush.residue (x + y) = F.toFlush.residue x + F.toFlush.residue y := by
  simp only [OriginFlush.residue, OriginFlush.flush, toFlush, map_add]
  abel

/-- Law 3 (quotient cancellation): `𝔯(x + ι o) = 𝔯 x`, cancelling any lifted main term. -/
theorem residue_add_lift (x : X) (o : O) :
    F.toFlush.residue (x + F.lift o) = F.toFlush.residue x := by
  rw [residue_add]
  have h0 : F.toFlush.residue (F.lift o) = 0 := F.toFlush.residue_lift o
  rw [h0, add_zero]

end AddFlush

/-- Main-term flush cancellation on a finite index set `s`:
if the total sum splits as `∑_{i ∈ s} f i = R + M` and the lifted main term satisfies
`(#s) * c = M`, then the flushed remainder sum `∑_{i ∈ s} (f i - c)` equals `R`. -/
theorem sum_sub_const_eq_of_flush {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c R M : ℝ)
    (hsum : ∑ i ∈ s, f i = R + M) (hmain : (s.card : ℝ) * c = M) :
    ∑ i ∈ s, (f i - c) = R := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum, hmain]
  ring

/-- Additive main-term cancellation (`AddFlush` Law 3 on `ℝ`):
if `d * (M - A) ≤ d * (M - R + B)` with `d > 0`, then `R ≤ A + B`. -/
theorem cancel_mainTerm_of_mul_le {d M R A B : ℝ} (hd : 0 < d)
    (h : d * (M - A) ≤ d * (M - R + B)) : R ≤ A + B := by
  have h1 := le_of_mul_le_mul_left h hd
  linarith

/-! ## 5. Discrete Positive-Part Truncation Identity (`PrimeError` Kernel) -/

/-- Exact finite positive-part truncation identity for any arithmetic weight `w : ℕ → ℝ`:
for `0 < z ≤ A`,
`∑_{1 ≤ ν ≤ ⌊z⌋} w(ν)/ν - (∑_{1 ≤ ν ≤ ⌊z⌋} w(ν))/z = ∑_{1 ≤ ν ≤ A} w(ν) (A/ν - A/z)⁺ / A`. -/
theorem gear_posPart_diff_sum (w : ℕ → ℝ) (A : ℕ) {z : ℝ} (hz : 0 < z) (hA : z ≤ A) :
    (∑ ν ∈ Icc 1 ⌊z⌋₊, w ν / ν) - (∑ ν ∈ Icc 1 ⌊z⌋₊, w ν) / z =
      ∑ ν ∈ Icc 1 A, w ν * (A / (ν : ℝ) - A / z)⁺ / A := by
  have hApos : (0 : ℝ) < A := hz.trans_le hA
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro ν hν1 hν2
    rw [Finset.mem_Icc] at hν1 hν2
    have h1 : (ν : ℝ) ≤ z := (Nat.le_floor_iff hz.le).mp hν1.2
    have hleA : ν ≤ A := by exact_mod_cast h1.trans hA
    exact absurd ⟨hν1.1, hleA⟩ hν2
  · intro ν hν2 hν1
    rw [Finset.mem_Icc] at hν1 hν2
    have hgt : z < ν := by
      by_contra hle
      push Not at hle
      exact hν1 ⟨hν2.1, (Nat.le_floor_iff hz.le).mpr hle⟩
    have hdiff_nonpos : (A : ℝ) / ν - (A : ℝ) / z ≤ 0 := by
      rw [sub_nonpos]
      exact div_le_div_of_nonneg_left hApos.le hz hgt.le
    rw [posPart_eq_zero.mpr hdiff_nonpos, mul_zero, zero_div]
  · intro ν hν1 _
    rw [Finset.mem_Icc] at hν1
    have hνpos : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
    have hνle : (ν : ℝ) ≤ z := (Nat.le_floor_iff hz.le).mp hν1.2
    have hdiff_nonneg : 0 ≤ (A : ℝ) / ν - (A : ℝ) / z := by
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left hApos.le hνpos hνle
    rw [posPart_eq_self.mpr hdiff_nonneg]
    field_simp [hApos.ne', hνpos.ne', hz.ne']

end Gear.CyclicCalculus
