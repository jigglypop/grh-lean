import Lib.PadicHodge.Comparison.CrystallineLimit

/-! Part of: Limits of crystalline representations with bounded weights are crystalline (known
result; see Lib.PadicHodge.Limit.LocalLimit).

Part of: Bloch–Kato finite local condition: rank formula and size of its annihilator (known result;
see Lib.PadicHodge.BlochKato.BlochKato).

This file: Crystalline cocycles modulo p^m: continuity, kernel of reduction, stability under
corestriction. Hodge–Tate projectors of crystalline lattices with bounded weights have rank-free
bounded denominators. -/

noncomputable section

section

open Module Nat crysCocycles PadicInt LinearMap LE DiscreteModule Function Classical AddSubgroup
  Fint Topology
variable {p} [ThePrime p] {Γ R T μ : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T]
  [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup μ] [𝒥 : OverGp Γ p]
  {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] (hj : IsOpenEmbedding 𝒥.toGp)

variable (T) in
/-- For a natural number m, the Z_p-submodule p^m T of T, the image of multiplication by p^m. -/
abbrev pPowMultiples m := (lsmul ℤ_[p] T (p ^ m)).range.toAddSubgroup

/-- For a finite free Z_p-module T, the quotient T/p^mT has (p^m)^d elements, where d is the
rank of T. -/
@[simp] lemma index_pPowMultiples m : (pPowMultiples T m).index = (p ^ m) ^ finrank ℤ_[p] T := by
  erw [index_eq_card, pPowMultiples, range_eq_map, card_congr (QuotSMulTop.equivQuotTensor
    ..).toEquiv, card_congr ((finBasis ..).baseChange _).equivFun.toEquiv, ← ker_toZModPow, card_pi,
    card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _)).1]; simp

/-- A chosen injective homomorphism from Z_p/p^m to the multiplicative group of Q̄_p, written
additively. -/
def zmodPowToUnits m : QuotSpan (p ^ m : ℤ_[p]) →+ DiscreteUnits (PadicAlgCl p) := (rootPowHom
  ..).1.comp (Ideal.Quotient.lift _ (toZModPow m) (by simp [← ker_toZModPow])).toAddMonoidHom

lemma map_cyclotomicGp_smul [Module ℤ_[p] μ] (f : μ →+ DiscreteUnits (PadicAlgCl p)) {n} (h : ∀ x,
  p ^ n • f x = 0) x g : f ((cyclotomicGp g).1 • x) = unitsRep g (f x) :=
  (map_cycChar_smul f n h x).trans (cycCharMod_eq_iff_unitsRep.1 zmod_eq_natCast_val (h x)).symm

variable (h : IsPotCrys ρ) {S} [CommRing S] {V : DiscreteModule S Γ} {q : T →+ V} {m}

lemma nsmul_zmodPowToUnits x :
  p ^ m • zmodPowToUnits m x = 0 := by simp [← map_nsmul, ↓nsmul_quot_eq_zero]

include hj h

/-- Let j: Γ → G_p be an open embedding and T potentially crystalline, finite free over Z_p. For an
additive map q from T to a group μ with any topology, values killed by p^m, and x in Z_f(T), the map
q∘x is continuous. -/
lemma crysCocycles.continuous_comp [TopologicalSpace μ] (q : T →+ μ) (k : ∀ y, p ^ m • q y = 0)
    {x} (hx : x ∈ crysCocycles ρ) : Continuous (q ∘ x) := (isLocallyConstant_of_eventually_mul
  (nearOne_eq_nhds_one hj ▸ (eventually_eq_pow_smul h hx m).mono
  (by grind [apply_mul hx]))).continuous

variable (e : ∀ g x, q (ρ g x) = V.ρ g (q x)) (k : q.ker = pPowMultiples T m)

end

open Module Matrix IsScalarTower RingHom Function Algebra Submodule.Quotient BdRPlus algebraMap

