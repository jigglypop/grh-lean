import Lib.Cohomology.Etale.BijectiveComparisons
import Lib.PadicComparison.Descent.ReductionModP

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Flat change of coefficients in Ext cohomology is a map of delta-functors. -/
seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor


open CategoryTheory TensorProduct Function Module Flat Abelian.Ext H Comparison LongExactSeq Functor
variable {C C'} [Category C] [Category C'] {S T M} [CommRing S] [CommRing T] [Algebra S T]
  [AddCommGroup M] [Module S M] [Module T M] [IsScalarTower S T M] {Φ : C ⥤ ModuleCat S} {Φ' φ}
  {N K : AbFunctor C} {N' : AbFunctor C'} {n} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)

@[simp] lemma baseChangeMap_tmul m x : baseChangeMap T M N Φ n (m ⊗ₜ x) =
  push N (tensorWith.mk T m Φ) n x := (rfl)

/-- For β: Φ∘φ → Φ' of functors to S-modules and α: N' → N∘φ, the comparison map H^n(N, Φ) →
H^n(N', Φ') as an S-linear map. -/
noncomputable def Comparison.pullₗ n : H N (moduleCoeff Φ) n →ₗ[S] H N' (moduleCoeff Φ') n :=
  {(ofModuleHom _ β).pull α n
  with map_smul' _ := by apply pull_push ⟨φ, _⟩; ext; apply_rules [ULift.ext, LinearMap.map_smul]}

lemma push_homReprEquiv_symm β A x : push _ β 0 (mk₀ ((homReprEquiv A K).symm x)) =
  mk₀ ((homReprEquiv A N).symm (β A x)) := (mk₀_comp_mk₀ ..).trans
  (congrArg _ ((Equiv.eq_symm_apply _).2 (congrArg _ ((homReprEquiv ..).1.4 x))))

lemma Ten.freeAb_reprBy A : AllBijective (baseChangeMap T M (freeAb (reprBy A)) Φ ·) := Nat.rec
  ((bijective_iff_of_comm_sq (by induction · <;> simp_all [mk₀_add]; apply push_homReprEquiv_symm)
  (((addEquiv₀.trans ((homReprEquiv ..).trans .ulift)).symm.toLinearEquiv (M :=
  Φ A) (by solve_by_elim [push_homReprEquiv_symm, symm])).lTensor M).bijective (mk₀_bijective ..)).1
  ((homReprEquiv ..).trans .ulift).symm.bijective) (by simp [Bijective, Surjective, nontriviality])

/-- Restriction along φ from H^n(h_B, F) to the cohomology of Hom(B, φ –) with coefficients F∘φ
is bijective for all n; so the latter is F(B), in degree 0. -/
abbrev IsAcyclicAt (φ : C' ⥤ C) F B := IsBijective (.restrict φ F) (freeAbMap (𝟙 (φ ⋙ reprBy B)))

variable {β α D} [Category D] {Ψ : C ⥤ D}

