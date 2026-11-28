import Lib.ClassField.GreenbergWiles.ExtendCharacter
import Lib.ClassField.Places.UnramifiedCharacters
import Lib.ClassField.HeckeCharacter.CharacterLevels

/-! Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Existence, finiteness and algebraicity of tame algebraic characters of the norm-one
torus. p-adic absolute value of an algebraic Hecke character is given by its weights. Conjugates of
algebraic characters: modulus one, permuted weight, conjugated tame part. -/

open NumberField Units QuotientGroup Unitary Subgroup Circle CStarRing Function
section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ψ ψ' : ∀ w : FinPlace E, MulChar
  (ResField w) ℂ} (u : unitary (𝔸 E)) (φ : E →+* ℂ) (γ : unitary E) {S : Finset (FinPlace E)}

@[simp↓] lemma isUnit_reduceAt_unitary h w : IsUnit (reduceAt w ⟨u.1.2, h⟩) :=
  (reduceU1 w ⟨u, h, nofun⟩).isUnit

lemma norm_map_unitary : ‖φ γ‖ = 1 := norm_coe_unitary (map ⟨φ.1, by simp⟩ γ)

@[simp] lemma norm_unitary_fst v : ‖u.1.1 v‖ = 1 :=
  norm_of_mem_unitary (mem_iff_star_mul_self.2 congr($(u.2.1).1 v))

/-- Kronecker's theorem in a CM field E: an algebraic integer γ of E with γγ̄ = 1 satisfies γⁿ =
1, n the number of roots of unity in E. -/
lemma pow_torsionOrder_eq_one (h : IsIntegral ℤ γ.1) : γ.1 ^ torsionOrder E = 1 :=
  congr($(@pow_card_eq_one' (torsion E) _ ⟨toUnits ⟨⟨γ, h⟩, γ.2.imp Subtype.ext Subtype.ext⟩,
    (mem_torsion E).2 fun ⟨_, _, rfl⟩ ↦ norm_map_unitary ..⟩).1.1.1)

lemma finprod_tame_eq_prod_reduceU1 (hS : ∀ w ∉ S, ψ w = 1) h : ∏ᶠ w, ψ w (reduceAt w ⟨_, h⟩) =
  ∏ w ∈ S, ψ w (reduceU1 w ⟨u, h,
  nofun⟩) := finprod_eq_prod_of_mulSupport_subset _ (by simp_all [not_imp_comm, MulChar.one_apply])

end

variable {E : Type*} [Field E] [CMType E] {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
  (u : unitary (𝔸 E)) (φ : E →+* ℂ) (γ : unitary E) {S : Finset (FinPlace E)} {μ ν : AutChar E}
  {e : NumberField.InfinitePlace E → ℤ} {e' : NumberField.InfinitePlace E → ℤ}

lemma exists_unitary_of_mem_rationalU1 {u} : u ∈ rationalU1 → ∃ y : unitary E, toAdele (y : E) =
  u.1 := fun ⟨_, e⟩ ↦
  ⟨⟨_, mem_iff_star_mul_self.2 (toAdele.injective (by simp_all [← star_toAdele, u.2.1]))⟩, e⟩

namespace AutChar

lemma eq_of_mem_integralU1 {f g : _ → ℂ} (hS : ∀ w ∉ S, ψ w = 1) (k : ∀ u a, f u = g u * ∏ᶠ w,
  ψ w (reduceAt w ⟨u.1.2, a⟩)) u (a : u ∈ integralU1 S) : f u =
  g u := by simp_all [a.1, finprod_tame_eq_prod_reduceU1 _ hS, reduceU1, a.2]

instance HasWeight.one : HasWeight (E := E) 1 0 1 := ⟨by simp, by simp [MulChar.one_apply]⟩

lemma HasWeight.mul : μ.HasWeight e ψ → ν.HasWeight e' ψ' → (μ * ν).HasWeight (e + e') (ψ * ψ') :=
  fun ⟨a, _⟩ ⟨b, _⟩ ↦ ⟨(a.union b).subset (by grind [Pi.mul_def]), by simp_all
  [↓finprod_tame_eq_prod_reduceU1 (S := (a.union b).toFinset), zpow_add₀, ← norm_pos_iff, field]⟩

instance HasWeight.inv [h : μ.HasWeight e ψ] : μ⁻¹.HasWeight (-e) ψ⁻¹ := ⟨by simp [h.1], by
  simp +contextual [apply_eq, MulChar.inv_apply_eq_inv', finprod_inv_distrib, field]⟩

lemma HasWeight.zpow (h : μ.HasWeight e ψ) (n : ℤ) : (μ ^ n).HasWeight (n • e) (ψ ^ n) := by
  induction n <;> simp_all [zpow_add, add_mul, sub_eq_add_neg, one, mul]

/-- Let ψ be trivial off a finite set. A homomorphism χ : U(1)(𝔸) → ℂ, trivial on rational
points and equal to ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) on integral u, is a continuous unitary
character of weight e and tame part ψ. -/
lemma exists_hasWeight (χ : _ →* ℂ) (h : rationalU1 ≤ χ.ker) (hS : ∀ w ∉ S, ψ w = 1) (k : ∀ u a, χ u
  = (∏ v, u.1.1 v ^ e v) * ∏ᶠ w, ψ w (reduceAt w ⟨u.1.2, a⟩)) : ∃ μ, HasWeight μ e ψ ∧ ∀ u, μ.1 u =
  χ u := ⟨⟨⟨χ.codRestrict _ fun u ↦ mem_sphere_zero_iff_norm.2 (((lift (rationalU1 ⊔ integralU1 S)
  (normHom.toMonoidHom.comp χ) (by simp_all [LE.le, eq_of_mem_integralU1 hS k])).isOfFinOrder
  (isOfFinOrder_of_finite ↑u)).eq_one (by simp)), .subtype_mk (continuous_of_continuousAt_one _
  (.congr (by fun_prop (disch := simp)) (.symm (.mono ((isOpen_integralU1 S).mem_nhds (by simp))
  (eq_of_mem_integralU1 hS k))))) _⟩, (ext <| @h · ·)⟩,
  ⟨S.finite_toSet.subset (by grind), k⟩, by tauto⟩

/-- Let ψ be trivial off a finite set S. If ∏_v Φ_v(u)^{e(v)} · ∏_{w∈S} ψ_w(u mod w) = 1 for
every integer u of E with uū = 1, then some character of U(1)(𝔸), trivial on rational
points, has weight e and tame part ψ.

Known result: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field. -/
lemma exists_hasWeight_of_prod_eq_one (hS : ∀ w ∉ S, ψ w = 1) (h : ∀ (u : unitary E) a,
  (∏ v, Φ v ↑u ^ e v) * ∏ w ∈ S, ψ w (reduceAt w ⟨u, a⟩) = 1) : ∃ μ, HasWeight μ e ψ :=
  (exists_monoidHom_extend (integralU1 ∅).subtype (.toHomUnits ⟨⟨fun u ↦ (∏ v, u.1.1.1 v ^ e v) *
  ∏ w ∈ S, ψ w (reduceU1 w u), by simp⟩, by simp [mul_zpow, field]⟩) rationalU1 fun ⟨⟨_, _⟩,
  _⟩ a ↦ by obtain ⟨y, rfl⟩ := exists_unitary_of_mem_rationalU1 a; use ext (h ..)).elim fun χ H ↦
  ⟨_, (exists_hasWeight (.comp (coeHom ℂ) χ) (by simp_all [LE.le]) hS
  (finprod_tame_eq_prod_reduceU1 _ hS _ ▸ congr($(H.2 ⟨·, ·, nofun⟩).1))).choose_spec.1⟩

/-- For a finite set S of finite places, the group of pairs (μ, ψ): μ a character of U(1)(𝔸) of
weight 0 with tame part ψ, and ψ trivial outside S. -/
noncomputable def tameChars (S : Finset (FinPlace E)) := ofDiv {μ : _ × _ | HasWeight μ.1 0 μ.2 ∧
  ∀ w ∉ S, μ.2 w = 1} ⟨1, .one, by simp⟩ fun _ a _ b ↦ ⟨a.1.mul b.1.inv, by simp_all⟩

/-- There are finitely many characters of weight `0` and given tame level. -/
instance finite_tameChars : Finite (tameChars S) :=
  .of_injective (fun χ ↦ (toUnits.comp (lift (rationalU1 ⊔ integralU1 S)
  _ (sup_le χ.1.1.2 (ext <| by simp [eq_of_mem_integralU1 χ.2.2 χ.2.1.2 · ·]))), S.restrict χ.1.2))
  fun a b h ↦ by ext u; congrm $h.1 u; by_cases u ∈ S <;> simp_all [funext_iff, a.2.2, b.2.2]

end AutChar

variable {E : Type _} [Field E] [CMType E] {μ : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
