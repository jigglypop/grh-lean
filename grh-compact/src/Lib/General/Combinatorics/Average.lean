import Lib.General.Analysis.OstrowskiTaussky

/-! General lemmas of combinatorics (textbook or folklore).

This file: Localisation identity for Schur polynomials; extracting Schur weights by algebraic
independence of embeddings. Means, inner product, characters, irreducible characters, group-algebra
elements of a finite group. Elementary rules for means of complex functions over finite sets and
groups. -/
seal Finset.univ Finset.sum Finset.prod

open NumberField Matrix Submodule Polynomial Finset Lagrange Multiset Set SetLike Fintype
variable {a ι S K R} [Fintype ι] [Fintype S] [Field K] [CommRing R] [Algebra K R]

open MvPolynomial RingOfIntegers Finsupp ComplexConjugate Fint

attribute [simp↓ low] finsum_eq_sum_of_fintype

variable {G} [Group G] [Finite G] (f h : G → ℂ)

/-- The average of a complex function f on a finite set G: the sum of its values divided by the
cardinality of G. -/
noncomputable def finMean := finsum f / Nat.card G

/-- The inner product ⟨f, h⟩ of complex functions on a finite set: the average over g of conj
f(g) · h(g). -/
noncomputable def classInner := finMean fun g ↦ starRingEnd ℂ (f g) * h g

/-- For a complex function f on a finite group G, the element Σ f(g)·g of the group algebra
ℂ[G]. -/
@[simps] noncomputable def groupAlgElem : MonoidAlgebra ℂ G := ⟨Finsupp.equivFunOnFinite.symm f⟩

/-- The property of a function f : G → ℂ of being the character of some representation of G on
ℂ^n for some n. -/
def IsChar := ∃ V : FDRep ℂ G, V.character = f

/-- The function f : G → ℂ is a class function: f(xgx⁻¹) = f(g) for all g, x in G. -/
@[simp] abbrev IsClassFunction := ∀ g x, f (x * g * x⁻¹) = f g

/-- The property that f is a character with ⟨f,f⟩ = 1 and f(1)·avg_t(conj f(t)·h(ty)) =
⟨f,h⟩·f(y) for every class function h and every y. -/
def IsIrrChar := IsChar f ∧ classInner f f = 1 ∧ ∀ h, IsClassFunction h → ∀ y, f 1 * finMean
    (fun t ↦ starRingEnd ℂ (f t) * h (t * y)) = classInner f h * f y

variable {α β} {ι : _} [Finite α] [Finite β] {f : α → ℂ} {g}

attribute [local simp] finMean Finset.mul_sum sum_prod_type sum_div Equiv.sum_comp

omit [Finite α] in
lemma finMean_eq [Fintype α] : finMean f = (∑ x, f x) / Fintype.card α := by simp

@[simp] lemma finMean_const_mul c : finMean (c * f ·) = c * finMean f := by simp [mul_div]

lemma finMean_sum s (f : ι → α → ℂ) : finMean (∑ i ∈ s, f i ·) = ∑ i ∈ s,
  finMean (f i) := by simp [s.sum_comm]

@[simp] lemma finMean_const [Nonempty α] c : @finMean α (fun _ ↦ c) = c := by simp

lemma finMean_conj : finMean (conj <| f ·) = conj (finMean f) := by simp

lemma finMean_equiv (e : β ≃ α) (h : ∀ x, f (e x) = g x) : finMean f =
  finMean g := by simp [← h, card_congr e]

lemma finMean_prod f : @finMean (α × β) f = finMean fun x ↦ finMean (f ⟨x, ·⟩) := by simp; grind

lemma finMean_comp_surjective [AddGroup α] [AddGroup β] (p : α →+ β) (hp : (⇑p).Surjective) f :
  finMean (f <| p ·) = finMean f :=
  finMean_equiv (f := (f ·.1)) (.trans (.symm (.sigmaFiberEquiv p)) (.sigmaEquivProdOfEquiv
  (p.fiberEquivKerOfSurjective hp))) (by tauto) ▸ by simp [finMean_prod, -finMean]
