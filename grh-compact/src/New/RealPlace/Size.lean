import Lib.DiscreteSeries.Bruhat.FloorGroups

/-! Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Size filtrations; size bounds for minors, heads and group elements near two frames.
Q_j is `Shape.Form.unitriGroup`, 𝒩_{<j} is `Shape.Form.unipotentBelow`, w_p is `weylElem`. -/


open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}

/-- A size: sets B_i ∋ 0, 1 of A, stable under − and involution, B_iB_j ⊂ B_{i+j}, sums of ≤
rank+1 terms of B_i in B_{i+1}, Gram matrix and inverse in B₁. -/
structure Size where
  ofSize : ℕ → Set A
  mul_mem_ofSize {i j x y} : x ∈ ofSize i → y ∈ ofSize j → x * y ∈ ofSize (i + j)
  sum_mem_ofSize {i} {n : Type} [Fintype n] {f : n → A} :
    card n ≤ 𝔰.r + 1 → (∀ a, f a ∈ ofSize i) → ∑ a, f a ∈ ofSize (i + 1)
  neg_star_mem_ofSize {i x} : (-x ∈ ofSize i ↔ x ∈ ofSize i) ∧ (star x ∈ ofSize i ↔ x ∈ ofSize i)
  zero_one_mem_ofSize i : 0 ∈ ofSize i ∧ 1 ∈ ofSize i
  gram_mem_ofSize : (∀ i j, T.splitGram i j ∈ ofSize 1) ∧ ∀ i j, T.splitGram⁻¹ i j ∈ ofSize 1

variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}

/-- The element w_q⁻¹w_p of the unitary group of V over A, for the Weyl elements w_p, w_q of
length j. -/
noncomputable def weylRatio j p q := (weylElem j q)⁻¹ * (weylElem j p : T.G)

lemma coe_weylRatio : (weylRatio j p q : T.G).1.1 = diagonal fun i ↦ ite (floorOf i < j ⊓ 𝔰.ϱ) (ite
    (level i < 𝔰.ϱ) (p (floorOf i) / q (floorOf i)).1 (star (q (floorOf i) / p (floorOf i)).1))
  1 := by ext; simp [weylRatio, weylElem, mul_apply, diagonal, weylOn,
  division_def]; grind [oppositeIndex_spec]

lemma weylRatio_inv : (weylRatio j p q : T.G)⁻¹ = weylRatio j q p := rfl

/-- For a < ϱ, the number of basis indices of floor (`floorOf`) at least a + 1 is k + 1
+ 2(ϱ − (a + 1)), the rank of the orthogonal complement of the first a + 1 hyperbolic
planes. -/
lemma card_succ_le_floorOf : card {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} = 𝔰.k + 1 + 2 *
  (𝔰.ϱ - (a + 1)) := by simp [card_congr .subtypeSum, Fintype.card_subtype, filter_lt_eq_Ioi]; lia

namespace Size

/-- The vector v has size i: all its entries lie in B_i. -/
def vecsOfSize i := {v : n → A | ∀ a, v a ∈ S.ofSize i}

/-- The matrix X has size i: all its entries lie in B_i. -/
def HasMatSize i (X : Matrix l n A) := ∀ a b, X a b ∈ S.ofSize i

/-- The units p form a head of length j for the size S: the inverse of every product D_l =
p₁⋯p_l, l ≤ j, has size 1. -/
def IsHead j (p : ℕ → Aˣ) := ∀ l ≤ j, (∏ a ∈ .range l, p a)⁻¹.1 ∈ S.ofSize 1

attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le

lemma mem_ofSize_mono (h : α ∈ S.ofSize i) (e : i ≤ j := by lia) :
  α ∈ S.ofSize j := by grind [S.mul_mem_ofSize h (S.zero_one_mem_ofSize (j - i)).2]

lemma sub_mem_ofSize : α ∈ S.ofSize i → β ∈ S.ofSize i → α - β ∈ S.ofSize (i + 1) := by
  simpa [sub_eq_add_neg] using S.sum_mem_ofSize (f := ![α, -β]) (by simp +arith)

lemma HasMatSize.mono (h : S.HasMatSize i X) (e : i ≤ j := by lia) : S.HasMatSize j X :=
  (S.mem_ofSize_mono <| h · ·)

lemma HasMatSize.one : S.HasMatSize i (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by simp

lemma HasMatSize.sub : S.HasMatSize i X → S.HasMatSize i Z →
  S.HasMatSize (i + 1) (X - Z) := by simp_all [sub_mem_ofSize]

lemma dotProduct_mem_ofSize (h : ∀ a, v a ≠ 0 → w a ∈ S.ofSize i) (k : v ∈ S.vecsOfSize j) :
  w ⬝ᵥ v ∈ S.ofSize (i + j + 1) :=
  S.sum_mem_ofSize le_self_add (by grind [mul_mem_ofSize, zero_one_mem_ofSize, vecsOfSize])

lemma HasMatSize.mulVec : S.HasMatSize i X → v ∈ S.vecsOfSize j →
  X *ᵥ v ∈ S.vecsOfSize (i + j + 1) := fun h k _ ↦ dotProduct_mem_ofSize (by tauto) k

lemma HasMatSize.mul {Y : Matrix 𝔰.BesselIndex n A} : S.HasMatSize i X → S.HasMatSize j Y →
  S.HasMatSize (i + j + 1) (X * Y) := fun h k _ b ↦ h.mulVec (k · b) _

/-- Let JX = YᴴJ, J the Gram matrix of V. If every row n of Y with J_{nb} ≠ 0 has size i, then
the entry X_{ab} has size i + 4. -/
lemma adjoint_apply_mem_ofSize [IsHermUnit T.splitGram]
    {X Y} (e : T.splitGram * X = Yᴴ * T.splitGram) a b (h : ∀ n,
  T.splitGram n b ≠ 0 → Y n ∈ S.vecsOfSize i) : X a b ∈ S.ofSize (i + 4) :=
  nonsing_inv_mul_cancel_left _ X (‹IsHermUnit _›.2.map detMonoidHom) ▸ e ▸ mem_ofSize_mono
  (HasMatSize.mulVec S.gram_mem_ofSize.2 (fun m ↦
  dotProduct_mem_ofSize (by simpa using h · · m) (S.gram_mem_ofSize.1 · b)) a)

lemma HasMatSize.inv [IsHermUnit T.splitGram]
    (h : S.HasMatSize i x.1.1) : S.HasMatSize (i + 4) x⁻¹.1.1 :=
  (adjoint_apply_mem_ofSize (U.form_mul_inv_eq _) · · (by tauto))

variable {K : Set (U _)} (o : ∀ ⦃x⦄, x ∈ K → S.HasMatSize 1 x.1.1) (hj : j ≤ 𝔰.ϱ)
  (h' : ∃ η ∈ unitriGroup j, η * ((weylElem j p)⁻¹ * g) ∈ K) (h : s ∈ unitriGroup j ∧ s * g ∈ K)
include o hj h' h
