import Lib.PadicHodge.PeriodRings.BdR
import Lib.Cohomology.ProperBaseChange.ValuativeDensity

/-! Known result: Derived completeness for a principal ideal, with Nakayama, finiteness and
completed base change. Only a principal ideal, modules and Ext groups are treated here, and
completeness is the bijectivity of x_n - a x_(n+1) on sequences. Base change is for modules of
finite rank over a discrete valuation ring, where bounded torsion is shown by hand. Source: Stacks
Project 091N, 091P, 0G1U, 09BA, 0CQY; B. Bhatt, Torsion completions are bounded, JPAA (2019); L.
Positselski, Contraadjusted modules, contramodules, and reduced cotorsion modules, arXiv 1605.03934.

This file: Derived completeness: Nakayama, retracts, cohomology, comparison mod a, completed base
change. Tilting preserves products of two p-adic tests; product-preserving functors keep bijective
pairs. Period pairs; period sheaf on p-adic tests is additive; p♭ kills coefficients modulo p.
Functor of root systems with generator acting through roots of unity. -/

noncomputable section

section


open CoeffAction CategoryTheory Function Ideal TensorProduct Functor ModuleCat ULift H Finset Fact
variable {C C'} [Category C] [Category C'] {S} [CommRing S] {N G : AbFunctor C} {N' G' : AbFunctor
  C'} {φ} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S} {Φ'} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶
  G} {p} [ThePrime p] {B} [CommRing B] [Algebra S B] {W} [CommRing W] {π : W} {X E Y F : Type*}
  [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E] [AddCommGroup Y]

variable (π X) in
/-- The W-module X is π-complete: the map (x_n) ↦ (x_n − π x_{n+1}) on sequences in X is
bijective. -/
abbrev IsDerivedComplete := Bijective (shiftDiff X π)

lemma IsDerivedComplete.of_isAdicComplete (_ : IsAdicComplete (span {π}) X) :
  IsDerivedComplete π X := ⟨out, out⟩

lemma IsDerivedComplete.exists_eq_of_approx (hD : IsDerivedComplete π X) (hF :
  IsDerivedComplete π E) (f : E →ₗ[W] X) (g : F → X) (h : ∀ x, ∃ n y, g x = f n +
  π • g y) x : ∃ n, f n = g x := mem_range_of_approx (s := ⟨hF.2⟩) (i := ⟨hD.1⟩) f (by simp) g h x

lemma IsDerivedComplete.pi {ι} (h : IsDerivedComplete π X) : IsDerivedComplete π (ι → X) :=
  (swap_bijective.comp h.comp_left).comp swap_bijective

attribute [local simp] shiftDiff smul_eq_push smul_sub funext_iff

/-- If E is π-complete and linear maps a: E → X, b: X → E have ab = π^m, then X is π-complete. -/
lemma IsDerivedComplete.of_retract (hF : IsDerivedComplete π E) m (a : E →ₗ[W] X) (b :
  X →ₗ[W] E) (h : ∀ x, a (b x) = π ^ m • x) :
  IsDerivedComplete π X := let g (y u : ℕ → _) j := ∑ i ∈ range m, π ^ i • y (j + i) + a (u (j + m))
  have t x : g (shiftDiff _ π x) (b ∘ x) = x := by
    simp_all [g, smul_smul, ← pow_succ, add_assoc, sum_range_sub' _]
  by use fun x y e ↦ t x ▸ t y ▸ congrArg₂ g e (hF.1 (by simpa using congr(b ∘ $e))), fun y ↦
    (hF.2 (b ∘ y)).imp' (g y) fun u e ↦ .trans (by simp [g, ← e, smul_sum]; grind [smul_comm]) (t y)

lemma IsDerivedComplete.congr (e : E ≃ₗ[W] X) (h : IsDerivedComplete π E) : IsDerivedComplete π X :=
  h.of_retract 0 e e.symm (by simp)

/-- Let W be a discrete valuation ring with uniformiser π, S a W-algebra, a the image of π. If W and
the W-module X are π-complete, S is a-complete and linearly independent subsets of X are finite,
then S ⊗_W X is a-complete (`IsDerivedComplete`). -/
lemma IsDerivedComplete.baseChange [IsDomain W] [IsDiscreteValuationRing W] (h :
  Irreducible π) (hD : IsDerivedComplete π X) (hW : IsDerivedComplete π W) (hS :
  IsDerivedComplete (algebraMap W S π) S) (hf : Module.rank W X < .aleph0) : IsDerivedComplete
  (algebraMap W S π) (S ⊗[W] X) := have ⟨s, hs, hs'⟩ := exists_maximal_linearIndepOn W id
  have ⟨_⟩ := Cardinal.lt_aleph0_iff_fintype.1 (hs.cardinal_le_rank.trans_lt hf)
  let τ := Fintype.linearCombination W _
  have ⟨m, r, H⟩ : ∃ j r, ∀ y, ∃ z, π ^ j • (r + π ^ j • (y + π • z)) ∈ τ.range := by
    by_contra! y; choose y hy using y
    let t := (Nat.fold · (fun j _ s ↦ s + π ^ j • y j s) 0)
    have ⟨u, hu⟩ := hD.2 fun j ↦ y j (t j)
    have ⟨a, o, ha⟩ := dite _ (fun _ ↦ ⟨1, by aesop⟩) (hs' (u 0))
    obtain ⟨n, c, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible o h
    use hy n (t n) (u n.succ) (by simpa [τ, ← congrFun hu, mul_smul, ← (by
      induction · <;> simp [t, ← congrFun hu, *]; module : ∀ j, u 0 = t j + π ^ j • u j)] using ha)
  .of_retract (hS.pi.congr (piScalarRight ..).symm) (m + m) (τ.baseChange S) (.baseChange _
    (.codRestrictOfInjective (π ^ (m + m) • 1) τ hs.fintypeLinearCombination_injective (id
    (hD.exists_eq_of_approx hW.pi τ _
    fun y ↦ by choose z u e using H; use u y - u 0, z 0 - z y; simp [e]; module
    )))) (by induction · <;> simp_all [← map_pow])

/-- If every value of the functor Φ to S-modules is a-complete (`IsDerivedComplete`), then the
cohomology H^n(N, Φ) is a-complete for every N and every degree n. -/
lemma IsDerivedComplete.cohomology (h : ∀ A, IsDerivedComplete a (Φ A)) N n :
  IsDerivedComplete a (_root_.H N (moduleCoeff Φ) n) := (Comparison.bijective_iff_of_comm_sq (by
  simp [← push_comp]; use (fun _ ↦ congr($((pushHom ..).map_sub ..) ·).symm))
  (pi_bijective ..) (pi_bijective ..)).1 (push_bijective_of_isIso
  (isoOfAppBijective (piAbFunctor.lift (_ - _)) (h · |>.congr moduleEquiv.symm)).isIso_hom _)

/-- The sequence 0 → Φ → Φ → G → 0 of coefficient functors, formed by multiplication by a and by
q, is short exact. -/
abbrev ModShortExact (a : S) (q : moduleCoeff Φ ⟶ G) := ∃ w,
  (ShortComplex.mk (End.asHom (act a)) q w).ShortExact

/-- Let q: Φ → F be a natural additive map and m a natural number. If each Φ(A) has no m-torsion
and each q_A is onto with kernel mΦ(A), then 0 → Φ → Φ → F → 0, formed by m and q, is exact. -/
lemma modShortExact_of_isReductionMod {F} {q : Φ ⋙ forget₂ _ _ ⟶ F} {m : ℕ} (h : ∀ A,
  IsSMulRegular (Φ A) m ∧ IsReductionMod m (q A)) : ModShortExact ↑m (whiskerRight q _) := by
  simp [IsSMulRegular, IsReductionMod, forall_and, ← Nat.cast_smul_eq_nsmul S] at h
  exact ⟨_, (shortExact_of_app (α := whiskerRight ((m : S) • 𝟙 Φ) _) (g := q) h.1 h.2.2
    h.2.1).2.map_of_exact ((whiskeringRight ..).1 AddCommGrpCat.uliftFunctor)⟩

lemma ModShortExact.exists_smul_eq_of_push_eq_zero (h : ModShortExact a q) {n} x :
  push N q n x = 0 → ∃ y, a • y = x := x.covariant_sequence_exact₂ N h.2

lemma IsCompleteTorsionFree.isDerivedComplete (h : IsCompleteTorsionFree B) :
  IsDerivedComplete (p : S) B := .of_isAdicComplete (isAdicComplete_over_base h.2)

open AdicCompletion Submodule.Quotient LinearMap IsScalarTower Comparison LinearEquiv

section

omit [ThePrime p]

/-- If an additive map q on the p-adic completion of a ring B is onto with kernel the multiples
of p, the same holds for its composite with the natural map from B. -/
lemma IsReductionMod.comp_algebraMap {q : PadicCompletion B p →+ X} (h : IsReductionMod p q) :
    IsReductionMod p (q.comp (algebraMap B _).toAddMonoidHom) := ⟨h.1.forall.2
  (exists_approx · 1 |>.imp (by simp_all [dvd_def, sub_eq_iff_eq_add, IsReductionMod, Exact])),
  (by simpa [h.2 _, dvd_def, eq_comm] using @pow_dvd_iff _ _ ↑p 1 ·)⟩

end

variable (S p)

/-- The natural transformation from the identity functor on commutative S-algebras to the p-adic
completion functor, given by the canonical map from B to its completion. -/
def algCompletion.of : 𝟭 _ ⟶ algCompletion S p :=
  ⟨fun _ ↦ CommAlgCat.ofHom (toAlgHom ..), by delta algCompletion; aesop⟩

/-- The functor sending an S-module to its p-adic completion. -/
def moduleCompletion : ModuleCat S ⥤ ModuleCat S :=
  .mk _ (ofHom <| .restrictScalars _ <| map (span {↑p}) ·.1)

instance : (moduleCompletion S p).Additive := ⟨hom_ext (map_ext'' _ rfl)⟩

end

open CategoryTheory Limits PadicTest Perfection Equiv Function Algebra TensorProduct TimesBNat
  PreTilt SingleObj

/-- If S-linear maps f : X → Y and g : X → Z give a bijection X → Y × Z, and U from S-modules to
sets preserves finite products, then U(X) → U(Y) × U(Z) is bijective. -/
lemma Function.Bijective.map_prod {S} [Ring S] {X Y Z : ModuleCat S} {f : X ⟶ Y}
  {g : X ⟶ Z} (b : Bijective fun x ↦ (f x, g x)) (U : _ ⥤ Type*) [PreservesFiniteProducts U] :
  Bijective fun x ↦ (U.map f x, U.map g x) := ((mapIsLimitOfPreservesOfIsLimit U _ _
  ((Y.binaryProductLimitCone Z).2.ofPointIso (i := by rwa [ConcreteCategory.isIso_iff_bijective]
  ))).conePointUniqueUpToIso (Types.binaryProductLimit ..)).toEquiv.bijective

/-- The functor sending a p-adic test S to its tilt S^♭, as an O^♭-module, preserves binary products
of tests. -/
lemma bijective_prod_tilt {p} [ThePrime p] {c d d' : PadicTest} (f : c ⟶ d) (g : c ⟶ d') (b :
  Bijective fun x ↦ (f.1 x, g.1 x)) : Bijective fun x ↦
  ((asModules tilt).map f x, (asModules _).map g x) := ((quotientMulEquiv
  ..).bijective_comp _).1 ((((ofBijective _ b.comp_left).trans (arrowProdEquivProdArrow
  ..)).subtypeEquiv (by simp [← b.1.eq_iff, forall_and])).trans (subtypeProdEquivProd.trans
  ((quotientMulEquiv ..).1.prodCongr (quotientMulEquiv ..).1))).bijective

section

variable (p S) [CommRing S] (K) [CommRing K] [Algebra S K] [ThePrime p] [Algebra Ainf S] {Ψ}

/-- The A_inf-algebra S is p-torsion-free and p-adically complete, p divides the image of ξ in
S, and the image of τ in the S-algebra K is a unit. -/
structure IsPeriodRingPair extends isCompleteTorsionFree : IsCompleteTorsionFree S where
  dvd_xi : ↑p ∣ algebraMap _ S xi
  isUnit_tau : IsUnit (algebraMap S K (algebraMap _ S tau))

variable {p S}

variable {K}

end

variable {p} [ThePrime p] {C} [Category C] (F : AbFunctor C) (ψ : C ⥤ CommAlg OC)
