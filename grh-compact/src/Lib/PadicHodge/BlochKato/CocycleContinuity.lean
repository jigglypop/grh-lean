import Lib.PadicHodge.Crystalline.Jumps

/-! Part of: Bloch–Kato finite local condition: rank formula and size of its annihilator (known
result; see Lib.PadicHodge.BlochKato.BlochKato).

This file: Filtered de Rham frame; extensions by crystalline cocycles are admissible; such cocycles
are continuous. -/


variable {p} [ThePrime p] {Γ R T C : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T]
  [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup C] [Module R C]
  [OverGp Γ p] {ρ : Representation R Γ T}
open Algebra Submodule Classical Matrix IsScalarTower Finset Function NonarchimedeanGroup algebraMap

open Filter Module LinearMap PadicInt crysCocycles
variable (a : C →ₗ[R] crysCocycles ρ) [Free ℤ_[p] T]

/-- The extension of the trivial module C by T along an R-linear map a: C → Z_f(T): the
representation on T × C with g(x, e) = (gx + a(e)(g), e). -/
@[local simp] noncomputable def extensionRep : Representation R Γ (T × C) := ⟨⟨fun g ↦
  ((ρ g).coprod (proj g ∘ₗ (crysCocycles ρ).subtype ∘ₗ a)).prod (snd ..), by
  ext <;> simp; simpa using apply_mul (a _).2 1 1⟩, by
  intros; ext <;> simp [apply_mul (a _).2, add_comm]⟩

/-- If `IsAdmissible` holds for ρ and F, it holds, with the same F, for the extension of the
trivial module C by T defined by an R-linear family a of crystalline cocycles. -/
lemma isAdmissible_extensionRep [Module ℤ_[p] C] [IsScalarTower ℤ_[p] R C]
    {F} (h : IsAdmissible ρ F) : IsAdmissible (extensionRep a) F :=
  isAdmissible_of_one_tmul_mem_span fun (l, x) ↦ (a x).2.rec fun y e ↦
  (sub_mem_iff_left _ (h.baseChange_mem_span_fixedPeriods (f := inl ..) (by simp) (1 ⊗ₜ l + y))).1
  (subset_span (.of_forall fun g ↦ by rw [map_sub, tensorAction_periodTensorMap (R := R), map_add,
  ← add_eq_of_eq_sub (e g)] <;>
  simp [tensorAction, periodTensorMap, ← sub_sub, ← TensorProduct.tmul_sub]))

/-- Let T be finite over R and free over Z_p, and a: C → Z_f(T) be R-linear. For u ≠ 0, the
multiplicity of the jump u at γ in the extension `extensionRep` a is at most that in T. -/
lemma jump_extension_le [Module.Finite R T] {γ u} (hu : u ≠ 0) : jump (extensionRep a) γ u ≤ jump ρ
  γ u := finrank_le_finrank_of_injective (.of_ker (hodgeTateMaps.pull (inl ..) (by simp)) fun f
  e ↦ by ext; apply
  tate_eq_zero_of_chi_twist (neg_ne_zero.2 hu) (nhds_one_le_map_nearOne Γ ((f.2 _).mono fun _
  ↦ (·.symm.trans (by simpa [← sub_mem_ker_iff, Prod.sub_def] using! congr($e.1 _))))))

