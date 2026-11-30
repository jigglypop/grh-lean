import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zero-Gear Hub & `Ω_1 ≃+ ℤ` Residue Homomorphism (Lean 4.35 Port)

Ported from `PrincipiaDiscreta` (`Ch1_OriginGearAlgebra` §§1–2 and `Ch2_OriginFlushBridge` §1):
* Gear group `Omega M` (`ℤ × Fin M` with carry cocycle `carry`, valuation `nuEquiv : Omega M ≃+ ℤ`,
  `carry_trivial_iff`).
* Zero gear `OriginSpace := ZMod 1` (`X₀`), initial & terminal universal properties
  (`originSpace_initial`, `originSpace_terminal`, `hub_comp_eq_zero`, `IsInitialGear`,
  `IsTerminalGear`, `zmod_isInitialGear_iff`, `zmod_isTerminalGear_iff`, `zero_gear_hub_spec`).
* Winding equivalence `windingEquiv : Omega 1 ≃+ ℤ`.
* Hub factorization `ThroughZeroGear φ`, annihilation (`zero_gear_hub_annihilates`,
  `throughZeroGear_iff`), and winding residue homomorphism `residueHom r : Omega 1 →+ G`
  (`residueHom_apply`, `residueHom_through_iff`).

Zero custom axioms; zero `sorry`.
-/

namespace Gear.PD.OriginGearHub

/-! ## 1. Gear Group `Ω_M` (`Ch1_OriginGearAlgebra` §1) -/

/-- Element of the gear group `Ω_M = ℤ × ℤ_M`: winding number `w` and residue `r`. -/
@[ext]
structure Omega (M : ℕ) where
  w : ℤ
  r : Fin M

namespace Omega

variable {M : ℕ}

/-- Carry cocycle `c_M(r, r') = ⌊(r + r') / M⌋`. -/
def carry (a b : Fin M) : ℤ := ((a.val + b.val) / M : ℕ)

/-- Valuation map `ν_M(w, r) = w M + r`. -/
def nu (x : Omega M) : ℤ := x.w * M + x.r.val

/-- Carry addition `(w, r) ⊕_M (w', r') = (w + w' + c_M(r, r'), (r + r') mod M)`. -/
instance : Add (Omega M) := ⟨fun x y => ⟨x.w + y.w + carry x.r y.r, x.r + y.r⟩⟩

theorem add_w (x y : Omega M) : (x + y).w = x.w + y.w + carry x.r y.r := rfl

theorem add_r (x y : Omega M) : (x + y).r = x.r + y.r := rfl

theorem carry_mul_add (a b : Fin M) :
    carry a b * (M : ℤ) + ((a + b : Fin M).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) := by
  unfold carry
  rw [Fin.val_add]
  have h := Nat.div_add_mod (a.val + b.val) M
  have h' : ((M * ((a.val + b.val) / M) + (a.val + b.val) % M : ℕ) : ℤ) =
      ((a.val + b.val : ℕ) : ℤ) := by
    rw [h]
  push_cast at h' ⊢
  linarith

theorem carry_eq_zero_or_one (a b : Fin M) : carry a b = 0 ∨ carry a b = 1 := by
  unfold carry
  have h : (a.val + b.val) / M < 2 := Nat.div_lt_of_lt_mul (by omega)
  generalize (a.val + b.val) / M = q at h ⊢
  omega

theorem nu_add (x y : Omega M) : nu (x + y) = nu x + nu y := by
  unfold nu
  rw [add_w, add_r]
  linear_combination carry_mul_add x.r y.r

variable [NeZero M]

theorem natCast_pos : (0 : ℤ) < (M : ℤ) := by
  exact_mod_cast NeZero.pos M

theorem toNat_emod_lt (n : ℤ) : (n % (M : ℤ)).toNat < M := by
  have h1 := Int.emod_nonneg n (natCast_pos (M := M)).ne'
  have h2 := Int.emod_lt_of_pos n (natCast_pos (M := M))
  omega

/-- Coordinate map `Ψ_M(n) = (n ediv M, n emod M)`. -/
def Psi (n : ℤ) : Omega M := ⟨n / M, ⟨(n % (M : ℤ)).toNat, toNat_emod_lt n⟩⟩

theorem Psi_w (n : ℤ) : (Psi n : Omega M).w = n / M := rfl

theorem Psi_r_val (n : ℤ) : (((Psi n : Omega M).r.val : ℕ) : ℤ) = n % M :=
  Int.toNat_of_nonneg (Int.emod_nonneg n (natCast_pos (M := M)).ne')

theorem nu_Psi (n : ℤ) : nu (Psi n : Omega M) = n := by
  unfold nu
  rw [Psi_w, Psi_r_val]
  exact Int.ediv_mul_add_emod n M

theorem Psi_nu (x : Omega M) : Psi (nu x) = x := by
  have hr0 : (0 : ℤ) ≤ x.r.val := Int.natCast_nonneg _
  have hrM : (x.r.val : ℤ) < M := by exact_mod_cast x.r.isLt
  have h : (x.w * M + x.r.val) / (M : ℤ) = x.w ∧ (x.w * M + x.r.val) % (M : ℤ) = x.r.val :=
    (Int.ediv_emod_unique natCast_pos).2 ⟨by ring, hr0, hrM⟩
  refine Omega.ext h.1 (Fin.ext ?_)
  change ((x.w * M + x.r.val) % (M : ℤ)).toNat = x.r.val
  rw [h.2, Int.toNat_natCast]

theorem nu_injective : Function.Injective (nu : Omega M → ℤ) :=
  Function.LeftInverse.injective Psi_nu

instance : Zero (Omega M) := ⟨⟨0, 0⟩⟩
instance : Neg (Omega M) := ⟨fun x => Psi (-nu x)⟩
instance : Sub (Omega M) := ⟨fun x y => Psi (nu x - nu y)⟩
instance : SMul ℕ (Omega M) := ⟨fun n x => Psi (n * nu x)⟩
instance : SMul ℤ (Omega M) := ⟨fun n x => Psi (n * nu x)⟩

theorem zero_w : (0 : Omega M).w = 0 := rfl
theorem zero_r : (0 : Omega M).r = 0 := rfl

theorem nu_zero : nu (0 : Omega M) = 0 := by simp [nu, zero_w, zero_r]
theorem nu_neg (x : Omega M) : nu (-x) = -nu x := nu_Psi _
theorem nu_sub (x y : Omega M) : nu (x - y) = nu x - nu y := nu_Psi _
theorem nu_nsmul (x : Omega M) (n : ℕ) : nu (n • x) = n • nu x := by
  rw [nsmul_eq_mul]; exact nu_Psi _
theorem nu_zsmul (x : Omega M) (n : ℤ) : nu (n • x) = n • nu x := by
  rw [smul_eq_mul]; exact nu_Psi _

instance : AddCommGroup (Omega M) :=
  Function.Injective.addCommGroup nu nu_injective nu_zero nu_add nu_neg nu_sub nu_nsmul nu_zsmul

/-- Group isomorphism `Ω_M ≃+ ℤ`. -/
def nuEquiv : Omega M ≃+ ℤ where
  toFun := nu
  invFun := Psi
  left_inv := Psi_nu
  right_inv := nu_Psi
  map_add' := nu_add

/-- Zero-gear degeneracy: carry vanishes identically iff `M = 1`. -/
theorem carry_trivial_iff : (∀ a b : Fin M, carry a b = 0) ↔ M = 1 := by
  constructor
  · intro h
    by_contra hM
    have hM2 : 2 ≤ M := by
      have := NeZero.ne M
      omega
    have h1 := h ⟨M - 1, by omega⟩ ⟨1, by omega⟩
    have h2 : (M - 1 + 1) / M = 1 := by
      rw [Nat.sub_add_cancel (by omega), Nat.div_self (by omega)]
    simp only [carry, h2] at h1
    simp at h1
  · rintro rfl a b
    simp [carry]

end Omega

/-! ## 2. Zero Gear `X₀ = ℤ₁` & Hub Factorization (`Ch1_OriginGearAlgebra` §2, `Ch2_OriginFlushBridge` §1) -/

/-- The zero gear `X₀ = ℤ₁`, the residue component of the period-1 gear `Ω₁ = ℤ × ℤ₁`. -/
abbrev OriginSpace : Type := ZMod 1

/-- At `M = 1`, the residue collapses to `X₀` and `Ω₁ ≃+ ℤ` is the winding projection `x ↦ x.w`. -/
def windingEquiv : Omega 1 ≃+ ℤ where
  toFun x := x.w
  invFun k := ⟨k, 0⟩
  left_inv x := Omega.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' x y := by
    show x.w + y.w + Omega.carry x.r y.r = x.w + y.w
    rw [(Omega.carry_trivial_iff (M := 1)).2 rfl x.r y.r, add_zero]

theorem windingEquiv_apply (x : Omega 1) : windingEquiv x = x.w := rfl

instance originSpace_initial (A : Type*) [AddCommGroup A] : Subsingleton (OriginSpace →+ A) :=
  ⟨fun f g => AddMonoidHom.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

instance originSpace_terminal (A : Type*) [AddCommGroup A] : Subsingleton (A →+ OriginSpace) :=
  ⟨fun _ _ => AddMonoidHom.ext fun _ => Subsingleton.elim _ _⟩

/-- Every additive composition through `X₀` is the zero homomorphism. -/
theorem hub_comp_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ OriginSpace) (g : OriginSpace →+ B) : g.comp f = 0 :=
  AddMonoidHom.ext fun x => by
    rw [AddMonoidHom.comp_apply, Subsingleton.elim (f x) 0, map_zero, AddMonoidHom.zero_apply]

def IsInitialGear (X : Type) [AddCommGroup X] : Prop :=
  ∀ (A : Type) [AddCommGroup A], Subsingleton (X →+ A)

def IsTerminalGear (X : Type) [AddCommGroup X] : Prop :=
  ∀ (A : Type) [AddCommGroup A], Subsingleton (A →+ X)

theorem isInitialGear_iff (X : Type) [AddCommGroup X] : IsInitialGear X ↔ Subsingleton X := by
  constructor
  · intro h
    have h1 : AddMonoidHom.id X = 0 := @Subsingleton.elim _ (h X) _ _
    refine ⟨fun a b => ?_⟩
    have ha := DFunLike.congr_fun h1 a
    have hb := DFunLike.congr_fun h1 b
    simp only [AddMonoidHom.id_apply, AddMonoidHom.zero_apply] at ha hb
    rw [ha, hb]
  · intro _ A _
    exact ⟨fun f g => AddMonoidHom.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

theorem isTerminalGear_iff (X : Type) [AddCommGroup X] : IsTerminalGear X ↔ Subsingleton X := by
  constructor
  · intro h
    have h1 : AddMonoidHom.id X = 0 := @Subsingleton.elim _ (h X) _ _
    refine ⟨fun a b => ?_⟩
    have ha := DFunLike.congr_fun h1 a
    have hb := DFunLike.congr_fun h1 b
    simp only [AddMonoidHom.id_apply, AddMonoidHom.zero_apply] at ha hb
    rw [ha, hb]
  · intro _ A _
    exact ⟨fun _ _ => AddMonoidHom.ext fun _ => Subsingleton.elim _ _⟩

theorem zmod_isInitialGear_iff (M : ℕ) : IsInitialGear (ZMod M) ↔ M = 1 := by
  rw [isInitialGear_iff, ← not_nontrivial_iff_subsingleton, ZMod.nontrivial_iff, not_not]

theorem zmod_isTerminalGear_iff (M : ℕ) : IsTerminalGear (ZMod M) ↔ M = 1 := by
  rw [isTerminalGear_iff, ← not_nontrivial_iff_subsingleton, ZMod.nontrivial_iff, not_not]

theorem originSpace_isInitialGear : IsInitialGear OriginSpace :=
  (zmod_isInitialGear_iff 1).2 rfl

theorem originSpace_isTerminalGear : IsTerminalGear OriginSpace :=
  (zmod_isTerminalGear_iff 1).2 rfl

/-- Universal specification of the zero-gear hub `X₀ = ℤ₁` and `Ω₁ ≃+ ℤ`. -/
theorem zero_gear_hub_spec :
    IsInitialGear OriginSpace ∧ IsTerminalGear OriginSpace ∧
      (∀ M : ℕ, (IsInitialGear (ZMod M) ↔ M = 1) ∧ (IsTerminalGear (ZMod M) ↔ M = 1)) ∧
      (∀ a b : Fin 1, Omega.carry a b = 0) ∧ ∀ x : Omega 1, windingEquiv x = x.w :=
  ⟨originSpace_isInitialGear, originSpace_isTerminalGear,
    fun M => ⟨zmod_isInitialGear_iff M, zmod_isTerminalGear_iff M⟩,
    (Omega.carry_trivial_iff (M := 1)).2 rfl, windingEquiv_apply⟩

section Hub

variable {A B G : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup G]

/-- Factorization through the zero-gear hub `X₀`: `φ = g ∘ f` for `f : A →+ X₀`, `g : X₀ →+ B`. -/
def ThroughZeroGear (φ : A →+ B) : Prop :=
  ∃ (f : A →+ OriginSpace) (g : OriginSpace →+ B), φ = g.comp f

/-- Any additive homomorphism factoring through `X₀` vanishes identically. -/
theorem zero_gear_hub_annihilates {φ : A →+ B} (h : ThroughZeroGear φ) : φ = 0 := by
  obtain ⟨f, g, rfl⟩ := h
  exact hub_comp_eq_zero f g

/-- Factoring through `X₀` is equivalent to being the zero homomorphism. -/
theorem throughZeroGear_iff (φ : A →+ B) : ThroughZeroGear φ ↔ φ = 0 :=
  ⟨zero_gear_hub_annihilates, fun h => ⟨0, 0, by rw [h, AddMonoidHom.comp_zero]⟩⟩

/-- Residue homomorphism `residueHom r : Ω₁ →+ G`, sending `x ↦ x.w • r`. -/
def residueHom (r : G) : Omega 1 →+ G :=
  (zmultiplesHom G r).comp windingEquiv.toAddMonoidHom

theorem residueHom_apply (r : G) (x : Omega 1) : residueHom r x = x.w • r := by
  rw [residueHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, windingEquiv_apply,
    zmultiplesHom_apply]

/-- Zero-gear hub criterion: `residueHom r` factors through `X₀` iff `r = 0`. -/
theorem residueHom_through_iff (r : G) : ThroughZeroGear (residueHom r) ↔ r = 0 := by
  rw [throughZeroGear_iff]
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (windingEquiv.symm 1)
    have hw : (windingEquiv.symm (1 : ℤ)).w = 1 := by
      rw [← windingEquiv_apply, AddEquiv.apply_symm_apply]
    rwa [residueHom_apply, hw, one_zsmul, AddMonoidHom.zero_apply] at h1
  · rintro rfl
    ext x
    rw [residueHom_apply, smul_zero, AddMonoidHom.zero_apply]

end Hub

end Gear.PD.OriginGearHub
