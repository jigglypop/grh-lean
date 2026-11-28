import Lib.Shimura.Uniformisation.RiemannFormAdelic

/-! Known result: Hecke algebra of a pair and its action by correspondences on the base of a tower.
Here only a semigroup acts, and only far enough up the tower. The algebra is a subalgebra of the
group ring, and the cohomology theory is any linear functor for which the base is the invariants of
each cover. Source: Shimura, Introduction to the arithmetic theory of automorphic functions, 1971,
ch. 3 and 7–8.

Part of: Density of algebraic vectors, congruences to supercuspidal types; limits of eigensystems
(known result; see Lib.GaloisRep.WeightCongruence.WeightCongruence).

This file: Local GL_n at split places, spherical Hecke elements, commuting operators on base
cohomology. Existence of a wild supercuspidal-type character; principal level inside an open
subgroup. -/

noncomputable section

open NumberField Matrix CategoryTheory Set Module WithZero Valued IsLocalRing Gf FiniteField
  IsDedekindDomain.HeightOneSpectrum QuotientAddGroup QZ Polynomial Ideal Fintype IsPrime

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type} [Fintype n]
  {𝔑 : NumberField.RingOfIntegers E} {d₀ : ℕ} [HasQuadSubfield d₀ E] {k W : Type} [CommRing.{0} k]
  [AddCommGroup.{0} W] [Module k W] {π : Representation k (GL n (𝔸f E)) W} {w : SplitFinPlace E}
  (g : GL n (LocField w.1)) (s s' : SafePlace 𝔑 × ℕ) {x : W} (h : x ∈ levelSpace π (levelGU n 𝔑))

/-- The endomorphism of the unitary group {g : gᴴg = 1} of n × n matrices over R that applies the
involution of R to each entry. -/
def entryConj {R} [CommRing R] [StarRing R] :=
  (invTransposeGL.toMonoidHom.comp (U 1).subtype).codRestrict (U (1 :
  Matrix n n R)) fun g ↦ mul_eq_one_comm.1 (by simpa [-coe_units_inv] using! congr($(g⁻¹.2)ᵀ))

@[simp] lemma conjAtSplit_unitary :
  (conjAtSplit w g).1ᴴ * conjAtSplit w g = 1 := by simpa [U] using! (entryConj _).2

@[simp] lemma conjAtSplit_mem_GU : conjAtSplit w g ∈ GU E n := ⟨1, rfl, 1, by simp⟩

attribute [local simp] heckeSum cosetFn spanOn starRingEnd_apply Model.cosetSum mem_intGL

@[simp] lemma evalAt_conjAtSplit : .map (evalAt _) (conjAtSplit w g) =
  invTransposeGL g := congr(invTransposeGL $(atPlace_atSplit w.2 _))

@[simp] lemma dualComponent_conjAtSplit : dualComponent w (conjAtSplit w g) =
  g := by simp [dualComponent]

/-- A similitude g in GL_n(Ô) lies in the principal level K(𝔑) if at each place v dividing 𝔑 it has
the same v-component as some element of K(𝔑). -/
lemma mem_levelGU_of_local {g} (a : g ∈ GU ..) (b : g ∈ intGL n (Ô E)) (H : ∀ u, 𝔑 ∈ u.1 →
  ∃ κ ∈ levelGU n 𝔑, g.map (evalAt u) = κ.map (evalAt u)) : g ∈ levelGU n 𝔑 :=
  ⟨a, b, fun i j ↦ mem_span_iff_valuation_le.2 ⟨by aesop, fun u h ↦ (H u h).elim fun _ ⟨k,
  e⟩ ↦ congr(v ($e i j - _)).trans_le ((mem_span_iff_valuation_le.1 (k.2.2 i j)).2 u h)⟩⟩

include h

omit h

open LinearMap Submodule

end

attribute [-instance] instCoeTCOfCoe

variable {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)

attribute [local simp] Matrix.single_apply
  expUnit_eq_one_iff adicCompletionIntegers.isUnit_iff_valued_eq_one
  Subgroup.ofDiv exists_eq_mul_iff_v_le Matrix.transvection funext_iff
