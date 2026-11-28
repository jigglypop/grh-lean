import Lib.PadicHodge.BlochKato.BlochKato
import Lib.CM.FormalGroup.FormalHeight
import Lib.Weil.Construction.FockThetaFunctions

/-! Known result: Local Tate duality in degree 1, as an upper bound for orthogonal groups of
cocycles. Only the inequality is proved, not perfectness or the Euler characteristic formula. It is
proved outright when Galois acts through a p-group (Kummer theory, dévissage), and otherwise it
descends by a Sylow argument from a largest orthogonal pair, supplied by crystalline cocycles of a
twist. Source: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne,
Arithmetic Duality Theorems (2nd ed. 2006), I 2.3, 2.8.

This file: Dual crystalline lattices have complementary cocycle counts; index form of the local
duality inequality. -/

open Lift Module LE Submodule Function crysCocycles NeZero AddSubgroup Multiset Topology Nat Algebra
  LinearMap IsDiscreteValuationRing PadicInt MulAction Equiv DFunLike IsLocalGalois
variable {ℓ} [ThePrime ℓ] {R Γ : Type} [CommRing R] [PadicIntegerRing R ℓ] [Group Γ]
  [TopologicalSpace Γ] {L L' : GalLattice R Γ} [𝒥 : OverGp Γ ℓ] (hj :
  IsOpenEmbedding 𝒥.toGp) (h : IsPotCrys L.ρ) (h' : IsPotCrys L'.ρ) (b :
  L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L) (hb : ∀ g x y, b (L'.ρ g x) (L.ρ g y) = χ g • b x y)

omit [TopologicalSpace Γ] [OverGp Γ ℓ] in
/-- Let R be a discrete valuation ring, finite and free over ℤ_ℓ, and L a lattice over R. For
some ℤ_ℓ-linear form f on R, the map φ ↦ f ∘ φ is a bijection from Hom_R(L, R) onto
Hom_{ℤ_ℓ}(L, ℤ_ℓ). -/
lemma exists_perfect_pairing : ∃ f : Dual _ R, Bijective ((restrictScalarsₗ ℤ_[ℓ] R L R
    ℤ_[ℓ]).compr₂ f) := let D := Dual ℤ_[ℓ] R
  let := compHom (R := Rᵈᵐᵃ) D (algebraMap R Rᵐᵒᵖ)
  have e o y x : (o • y : D) x = y (o * x) := rfl
  have : IsScalarTower ℤ_[ℓ] R D := ⟨by aesop⟩
  have := Finite.right ℤ_[ℓ] R D
  have : IsTorsionFree R D := ⟨fun o ho ↦ (Algebra.IsAlgebraic.exists_smul_eq_mul ℤ_[ℓ] 1
    ho.ne_zero).elim fun c ⟨k, n, e⟩ ↦ .of_mul (a := c) fun _ ↦ by simp [mul_comm, ← e, n]⟩
  have t : D ≃ₗ[R] R := .ofFinrankEq _ _ (by
    simpa [finrank_linearMap, finrank_pos.ne', D] using finrank_mul_finrank ℤ_[ℓ] R D)
  by refine ⟨applyₗ (1 : R) ∘ₗ ↑t.symm.1, Equiv.bijective ⟨_, (t.1 ∘ₗ ⟨⟨fun x ↦ · ∘ₗ smulRight id
    x, ?_⟩, ?_⟩), ?_, ?_⟩⟩ <;> intro <;> simp [e, smul_smul, mul_comm, D, -smul_eq_mul, ←
    t.eq_symm_apply, ext_iff]

include h h' hb

include hj

/-- Local duality: L, L' potentially crystalline, perfectly paired by b into ℤ_ℓ(1), Γ → G_ℓ an open
embedding, A the image of Z_f(L) in V = L/ℓ^m. If A and S consist of continuous cocycles whose cup
products with H bound in ℚ̄_ℓ^×, then [S : S∩A] divides [Z_f(L') : H∩Z_f(L')]. -/
axiom IsPotCrys.relIndex_dvd_of_orthogonal [IsTopologicalGroup Γ]
    {m} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q :
  L →+ V} (l : IsLinearMap ℤ_[ℓ] q) (e₀ : ∀ g x, q (L.ρ g x) = V.ρ g (q x)) (o : Surjective q) (k :
  q.ker = pPowMultiples L m) {H S : AddSubgroup (Γ → _)} (hZ : ((crysCocycles L.ρ).toAddSubgroup.map
  (q.compLeft Γ)).carrier ∪ S ⊆ Z1 V.ρ) (hH : ∀ s ∈ ((crysCocycles L.ρ).toAddSubgroup.map
  (q.compLeft Γ)).carrier ∪ S, ∃ a, q ∘ a = s ∧ ∀ c ∈ H, (fun x ↦ zmodPowToUnits m (.mk'' (b
  (L'.ρ x.1 (c x.2)) (a x.1)))) ∈ B2 (unitsRep.comp toGp)) : ((crysCocycles L.ρ).toAddSubgroup.map
  (q.compLeft Γ)).relIndex S ∣ H.relIndex (crysCocycles L'.ρ).toAddSubgroup
