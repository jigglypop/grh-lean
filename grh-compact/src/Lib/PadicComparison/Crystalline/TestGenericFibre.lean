import Lib.PadicComparison.Completion.RootSystems

/-! Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline
(known result; see Lib.PadicComparison.Crystalline.CrystallineClasses).

This file: Completed divided power envelope, its universal property, lifts from perfect rings and
Witt vectors. -/

noncomputable section

open CategoryTheory CommAlgCat Ideal Quotient Nat Function Algebra TensorProduct Perfection
  WittVector IsScalarTower nonZeroDivisors AlgHom DFunLike
variable {p} [hp : ThePrime p] {S T} [CommRing S] [CommRing T] [Algebra S T] {x M} [CommMonoid M]
  [PerfectRing M p] (h : IsCompleteTorsionFree S) (E : CrysTest S)

include h

/-- If S is p-torsion-free and p-adically complete, then p lies in the ideal 𝔡(S) of the x such
that n! divides x^n for every n. -/
lemma IsCompleteTorsionFree.p_mem_pdIdeal : ↑p ∈ pdIdeal S := fun n ↦ (coprime_ordCompl hp.out
  n.factorial_ne_zero).cast.elim fun a ⟨b, _⟩ ↦ ((mem_jacobson_bot.1 (h.2.le_jacobson_bot _
  (subset_span rfl)) (-a)).dvd_mul_right.1 ⟨b, by grind [congr(($(ordProj_mul_ordCompl_eq_self n !
  p) : S)), factorization_def, hp.out]⟩).trans (pow_dvd_pow _ (padicValNat_factorial_le p n))

omit h

instance : CoeSort (CrysTest S) Type := ⟨(·.1)⟩

instance : HasUniqueDiv E := ⟨fun n a _ _ _ ↦
  E.2.1.pow n ((E.2.p_mem_pdIdeal n).elim (by grind [congr(($(mul_factorial_pred a) : E))]))⟩

variable (S) (J : Set T)

lemma powers_le_comap_powers (p : ℕ) {A B} [CommRing A] [CommRing B] (f : A →+* B) :
    .powers p ≤ (Submonoid.powers ↑p).comap f := by simp [Submonoid.powers_le]

/-- The ring S[1/p] obtained by inverting p in the ring S of a p-adic test. -/
abbrev PadicTest.GenericRing {p} [ThePrime p] (c : PadicTest) := Localization.Away (p : c.ProdRing)

lemma PadicTest.eq_zero_of_algebraMap_genericRing {p} [ThePrime p] (c : PadicTest) x (e :
  algebraMap c.ProdRing c.GenericRing x = 0) :
  x = 0 := (IsLocalization.Away.exists_of_eq _ (by simpa)).elim (c.isLeftRegular_p.pow · ·)
