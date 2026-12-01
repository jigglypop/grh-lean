import Statements
import New.Endgame.OneSidedCriterion
import Gear.CyclicCalculus
import Gear.SieveOperator
import Gear.GramSchur
import Gear.PD.Ch1_SeamCohomology
import Gear.PD.OriginGearHub

/-!
# Theta-Lift-Free 2-Hop Cut to GRH via `Gear` & `SeamCohomology`

This module isolates the exact 2-hop cut `eventually_primeError_le_rpow` with **zero** dependency on
`New.Data`, `Lib.Shimura`, `Lib.Weil`, `Lib.PadicHodge`, or `Lib.CM`:

1. **SeamCohomology formulation (`decaySubmodule`, `primeErrorSeamResidue`, `primeErrorRemHom`)**:
   Packages the one-sided positive excess `max (primeError d M x) 0` inside `Ch1.SeamCohomology`
   over the decay submodule `B(α) = { f | ∃ C ≥ 0, ∀ᶠ x, |f x| ≤ C x^{-α} }`, proving exact
   equivalence between `ThroughZeroGear (primeErrorRemHom d M α)`, `primeErrorSeamResidue = 0`,
   and the eventual one-sided bound `primeError d M x ≤ C x^{-α}`.
2. **Theta-lift-free 2-hop deduction of GRH / RH (`grh_of_primeErrorSeamCut`,
   `dirichletLZerosOnLine_of_primeErrorSeamCut`, `riemannZetaZerosOnLine_of_primeErrorSeamCut`)**:
   Closes `DirichletLNonvanishingRightOfHalf` and `RiemannZetaZerosOnLine` directly from
   `PrimeErrorSeamCut` via `entireL_ne_zero_of_primeError_le` (~16 files total, 0 theta-lift files).
3. **Abstract Gear height-sandwich reduction (`gear_height_sandwich_bound`)**:
   Extracts the exact two-sided covolume/height cancellation (`cancel_mainTerm_of_mul_le`) stripped
   of all Shimura/Weil structures so any candidate rational/Gear Gram lattice can plug in directly.
4. **Gear-plate tooth support (`lambdaClass_eq_zero_of_mod_ne_one`, `primeError_gear_plate_eq`)**:
   Shows `lambdaClass d M ν` lives strictly on the unit tooth `ν % M = 1` (for `M > 1`) and
   rewrites `primeError` via `Gear.CyclicCalculus.gear_posPart_diff_sum`.

Zero custom axioms; zero `sorry`.
-/

noncomputable section

namespace Gear.PrimeErrorCut

open Filter Real Complex DirichletCharacter ZMod ArithmeticFunction.vonMangoldt
open Gear.PD.Ch1.SeamCohomology
open Gear.PD.OriginGearHub

/-! ## 1. Decay Submodule & SeamCohomology 2-Hop Cut -/

/-- The ℝ-submodule of functions `f : ℝ → ℝ` with eventual decay `|f x| ≤ C * x ^ (-α)`. -/
def decaySubmodule (α : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := { f : ℝ → ℝ | ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop, |f x| ≤ C * x ^ (-α) }
  zero_mem' := ⟨0, le_rfl, Eventually.of_forall fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨C₁, hC₁, hf⟩ ⟨C₂, hC₂, hg⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
    filter_upwards [hf, hg] with x hfx hgx
    calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
      _ ≤ C₁ * x ^ (-α) + C₂ * x ^ (-α) := add_le_add hfx hgx
      _ = (C₁ + C₂) * x ^ (-α) := by ring
  smul_mem' := by
    rintro c f ⟨C, hC, hf⟩
    refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, ?_⟩
    filter_upwards [hf] with x hfx
    calc |c * f x| = |c| * |f x| := abs_mul c (f x)
      _ ≤ |c| * (C * x ^ (-α)) := mul_le_mul_of_nonneg_left hfx (abs_nonneg c)
      _ = |c| * C * x ^ (-α) := by ring

/-- Positive excess `max (primeError d M x) 0` capturing the one-sided prime remainder. -/
def primeErrorPos (d M : ℕ) [Fact d.Prime] [NeZero M] : ℝ → ℝ :=
  fun x => max (primeError d M x) 0

/-- SeamCohomology residue of the positive prime error in `H̄_η` modulo `decaySubmodule α`. -/
def primeErrorSeamResidue (d M : ℕ) [Fact d.Prime] [NeZero M] (α : ℝ) :=
  seamResidue (decaySubmodule α) (primeErrorPos d M)

/-- Winding residue homomorphism `Ω_1 →+ H̄_η` attached to `primeErrorSeamResidue`. -/
def primeErrorRemHom (d M : ℕ) [Fact d.Prime] [NeZero M] (α : ℝ) :=
  residueHom (primeErrorSeamResidue d M α)

theorem primeErrorPos_mem_decaySubmodule_iff (d M : ℕ) [Fact d.Prime] [NeZero M] (α : ℝ) :
    primeErrorPos d M ∈ decaySubmodule α ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop, primeError d M x ≤ C * x ^ (-α) := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [h] with x hx
    exact (le_max_left _ _).trans ((le_abs_self _).trans hx)
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [h, Ioi_mem_atTop (0 : ℝ)] with x hx hx0
    have hnonneg : 0 ≤ primeErrorPos d M x := le_max_right _ _
    rw [abs_of_nonneg hnonneg]
    exact max_le hx (mul_nonneg hC (rpow_nonneg hx0.le _))

/-- Exact equivalence between Zero-Gear factorization, vanishing of the SeamCohomology residue,
and the eventual one-sided bound `primeError d M x ≤ C * x ^ (-α)`. -/
theorem throughZeroGear_primeErrorRemHom_iff (d M : ℕ) [Fact d.Prime] [NeZero M] (α : ℝ) :
    ThroughZeroGear (primeErrorRemHom d M α) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop, primeError d M x ≤ C * x ^ (-α) := by
  rw [primeErrorRemHom, residueHom_through_iff, primeErrorSeamResidue,
    seamResidue_eq_zero_iff_mem, primeErrorPos_mem_decaySubmodule_iff]

theorem primeErrorSeamResidue_eq_zero_iff (d M : ℕ) [Fact d.Prime] [NeZero M] (α : ℝ) :
    primeErrorSeamResidue d M α = 0 ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop, primeError d M x ≤ C * x ^ (-α) := by
  rw [primeErrorSeamResidue, seamResidue_eq_zero_iff_mem, primeErrorPos_mem_decaySubmodule_iff]

/-- Any `C * x ^ (-α)` one-sided bound implies the unit-constant bound `x ^ (β - 1)` for every
`β > 1 - α`. -/
theorem eventually_primeError_le_rpow_of_throughZeroGear (d M : ℕ) [Fact d.Prime] [NeZero M]
    {α β : ℝ} (hgap : 1 - α < β) (h0 : ThroughZeroGear (primeErrorRemHom d M α)) :
    ∀ᶠ x in atTop, primeError d M x ≤ x ^ (β - 1) := by
  obtain ⟨C, hC, hbound⟩ := (throughZeroGear_primeErrorRemHom_iff d M α).mp h0
  have hpos : 0 < β - 1 + α := by linarith
  have hgrow : ∀ᶠ x : ℝ in atTop, C ≤ x ^ (β - 1 + α) :=
    (tendsto_rpow_atTop hpos).eventually_ge_atTop C
  filter_upwards [hbound, hgrow, Ioi_mem_atTop (0 : ℝ)] with x hx hCx hx0
  calc primeError d M x ≤ C * x ^ (-α) := hx
    _ ≤ x ^ (β - 1 + α) * x ^ (-α) := mul_le_mul_of_nonneg_right hCx (rpow_nonneg hx0.le _)
    _ = x ^ ((β - 1 + α) + (-α)) := (rpow_add hx0 _ _).symm
    _ = x ^ (β - 1) := by ring_nf

/-! ## 2. Pure 2-Hop Cut to GRH & RH (Zero Theta-Lift Dependencies) -/

/-- The pure 1D Gear/SeamCohomology 2-hop cut hypothesis: for every modulus `M ≠ 0`, every prime
`d ≡ 7 (mod 8)` coprime to `M`, and every decay exponent `α < 1/2`, the positive prime remainder
factors through the Zero-Gear hub `X₀`. -/
def PrimeErrorSeamCut : Prop :=
  ∀ (M : ℕ) [NeZero M] (d : Nat.Primes),
    d.1 % 8 = 7 → M.Coprime d.1 → ∀ α : ℝ, α < 1 / 2 →
      ThroughZeroGear (primeErrorRemHom d.1 M α)

/-- **Theta-lift-free 2-hop deduction of GRH (`DirichletLNonvanishingRightOfHalf`)**:
depends only on `entireL_ne_zero_of_primeError_le` and `Gear.PD.Ch1.SeamCohomology`. -/
theorem grh_of_primeErrorSeamCut (hcut : PrimeErrorSeamCut) :
    DirichletLNonvanishingRightOfHalf := by
  intro q hq χ ρ hρ hpole hzero
  set M := 18480 * q with hMdef
  have : NeZero M := ⟨by have := NeZero.ne q; omega⟩
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51 with hεdef
  have hε_pos : 0 < ε := by
    have h1 : (2⁻¹ : ℝ) < ρ.re ⊓ 1 := by
      rw [lt_inf_iff]
      exact ⟨by linarith, by norm_num⟩
    linarith
  have hβ_gt : (1 / 2 : ℝ) < 8 * ε + 2⁻¹ := by linarith
  have hβ_lt : 8 * ε + 2⁻¹ < ρ.re := by
    have hinf : ρ.re ⊓ 1 ≤ ρ.re := inf_le_left
    linarith
  have hα_lt : (1 / 2 : ℝ) - 7 * ε < 1 / 2 := by linarith
  have hgap : 1 - ((1 / 2 : ℝ) - 7 * ε) < 8 * ε + 2⁻¹ := by linarith
  have induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ = 0 := by
    rw [entireL]
    grind [LFunction_changeLevel, changeLevel_eq_one_iff]
  have hunit : IsUnit ((9240 * q - 1 : ℕ) : ZMod M) := by
    refine isUnit_iff_exists_inv.mpr ⟨((9240 * q - 1 : ℕ) : ZMod M), ?_⟩
    have hmul : (9240 * q - 1) * (9240 * q - 1) = M * (4620 * q - 1) + 1 := by
      have hge1 : 1 ≤ 9240 * q := by omega
      have hge2 : 1 ≤ 4620 * q := by omega
      zify [hge1, hge2]
      rw [hMdef]; push_cast; ring
    have hcast : (((9240 * q - 1) * (9240 * q - 1) : ℕ) : ZMod M) = 1 := by
      rw [hmul]; push_cast; simp
    simpa [Nat.cast_mul] using hcast
  refine entireL_ne_zero_of_primeError_le (M := M) (a := ((9240 * q - 1 : ℕ) : ZMod M))
    (β := 8 * ε + 2⁻¹) hβ_gt hunit (fun d hd => ?_) ρ hβ_lt
    (χ.changeLevel (dvd_mul_left q 18480)) induced
  have hcop_unit : IsUnit ((d.1 : ℕ) : ZMod M) := hd ▸ hunit
  have hcop : M.Coprime d.1 := (ZMod.isUnit_iff_coprime d.1 M).mp hcop_unit |>.symm
  have hd_mod8 : d.1 % 8 = 7 := by
    have h8dvd : 8 ∣ M := ⟨2310 * q, by rw [hMdef]; ring⟩
    have hmodM : d.1 ≡ 9240 * q - 1 [MOD M] :=
      (ZMod.natCast_eq_natCast_iff d.1 (9240 * q - 1) M).mp hd
    have hmod8 : d.1 ≡ 9240 * q - 1 [MOD 8] := hmodM.of_dvd h8dvd
    rw [Nat.ModEq] at hmod8
    omega
  have : Fact d.1.Prime := ⟨d.2⟩
  refine ⟨⟨hd_mod8, hcop⟩, ?_⟩
  exact eventually_primeError_le_rpow_of_throughZeroGear d.1 M hgap
    (hcut M d hd_mod8 hcop (1 / 2 - 7 * ε) hα_lt)

theorem dirichletLZerosOnLine_of_primeErrorSeamCut (hcut : PrimeErrorSeamCut) :
    DirichletLZerosOnLine := by
  have h := grh_of_primeErrorSeamCut hcut
  intro N hN χ s hs0 hs1 hz
  grind [h N, Complex.one_re, Complex.sub_re, → LFunction_one_sub_eq_zero,
    Complex.ext_iff, DirichletCharacter.gammaFactor, Complex.Gammaℝ_ne_zero_of_re_pos]

theorem riemannZetaZerosOnLine_of_primeErrorSeamCut (hcut : PrimeErrorSeamCut) :
    RiemannZetaZerosOnLine := by
  have h := grh_of_primeErrorSeamCut hcut
  intro s
  obtain _ := h 1 1 s, h 1 1 (1 - s), @Nat.or_exists_add_one, riemannZeta_zero
  simp_all
  grind [riemannZeta_def_of_ne_zero, completedRiemannZeta_one_sub, Complex.Gammaℝ_eq_zero_iff]

theorem riemannHypothesis_of_primeErrorSeamCut (hcut : PrimeErrorSeamCut) :
    RiemannHypothesis :=
  riemannZetaZerosOnLine_of_primeErrorSeamCut hcut

/-! ## 3. Abstract Theta-Lift-Free Gear Height-Sandwich Bound -/

/-- Pure 1D/Gram height-sandwich cancellation (`Gear.CyclicCalculus.cancel_mainTerm_of_mul_le`):
any rational/Gear lattice family of dimension `D_dim > 0` with `m > 0` lifts/shifts whose
log-covolume `V + 2δ` satisfies both a product-formula lower bound `D_dim * (h_main - E_low)` and
an upper bound `D_dim * (h_main - m * rem + E_up)` forces `rem ≤ (E_low + E_up) / m`. -/
theorem gear_height_sandwich_bound {D_dim m h_main V δ rem E_low E_up : ℝ}
    (hD : 0 < D_dim) (hm : 0 < m)
    (hLower : D_dim * (h_main - E_low) ≤ V + 2 * δ)
    (hUpper : V + 2 * δ ≤ D_dim * (h_main - m * rem + E_up)) :
    rem ≤ (E_low + E_up) / m := by
  have hboth : D_dim * (h_main - E_low) ≤ D_dim * (h_main - m * rem + E_up) :=
    hLower.trans hUpper
  have hcancel : m * rem ≤ E_low + E_up :=
    Gear.CyclicCalculus.cancel_mainTerm_of_mul_le hD hboth
  exact (le_div_iff₀ hm).mpr (by linarith)

/-! ## 4. Modular Gear-Plate Tooth Support for `primeError` -/

/-- For modulus `M ≥ 2`, the prime weight `lambdaClass d M ν` is supported exclusively on the
single gear tooth `ν % M = 1`. -/
theorem lambdaClass_eq_zero_of_mod_ne_one (d M : ℕ) [Fact d.Prime] (hM : 1 < M) {ν : ℕ}
    (hmod : ν % M ≠ 1) : lambdaClass d M ν = 0 := by
  unfold lambdaClass
  have hne : (ν : ZMod M) ≠ (1 : ZMod M) := by
    intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_one'' hM.ne'] at hval
    exact hmod hval
  have hres : @residueClass M 1 ν = 0 := by
    simp [hne]
  rw [hres, zero_mul]

/-- Exact Gear-plate positive-part rewriting of `primeError d M z` for `0 < z ≤ A`. -/
theorem primeError_gear_plate_eq (d M : ℕ) [Fact d.Prime] [NeZero M] (A : ℕ) {z : ℝ}
    (hz : 0 < z) (hA : z ≤ A) :
    primeError d M z =
      (∑ ν ∈ Finset.Icc 1 A, lambdaClass d M ν * (A / (ν : ℝ) - A / z)⁺) / (A : ℝ) -
        z.log / (Nat.totient M : ℝ) - (logDerivMean d M 1).re := by
  rw [primeError_eq_sum A hz hA, Finset.sum_div]

end Gear.PrimeErrorCut
