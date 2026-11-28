import Lib.GaloisRep.BaseChange.BaseChangePlaces
import Lib.ClassField.Global.CMNorms
import Lib.Shimura.IntegralModel.NeatLevel

/-! Part of: Comparison of simple trace formulas for unitary groups that differ only at real places
(known result; see Lib.LocalGL.TraceFormula.TraceComparison).

Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number (known
result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Finitely many double cosets of frames of given signature (finite class number). Changing
real signs of elliptic classes by a global element locally a norm. -/

open Finset Polynomial RingHom AdjoinRoot Algebra ComplexOrder Equiv IsAlgClosed Lagrange Matrix
  MulAction NumberField

variable {E n Z : Type} [Field E] [Fintype n] {y : GL n E}

/-- For y in GL_n(E) with separable characteristic polynomial P and an embedding t of E into ℂ,
the numbering `numberedRoots` lists the complex roots of t(P), each once. -/
lemma roots_eq_map_numberedRoots (h : y.1.charpoly.Separable) t : (y.1.charpoly.map t).roots =
  (@univ n).1.map (numberedRoots
  t y.1.charpoly) := Classical.epsilon_spec ((Function.Embedding.exists_of_card_eq_finset (s :=
  ⟨_, nodup_roots h.map⟩) (by simp [card_roots_eq_natDegree])).imp fun _ ↦ val_inj.2 ∘ .symm)

attribute [local simp] charpoly_map map_smul' eval_map map_aeval_matrix mul_assoc

lemma isRoot_numberedRoots (h : y.1.charpoly.Separable) t (i : n) : (y.map t).1.charpoly.IsRoot
  (numberedRoots t y.1.charpoly i) := isRoot_of_mem_roots (by simp [roots_eq_map_numberedRoots h])

variable [CMType E]

lemma eval_interpolate_univ_node (r : n ↪ ℂ) f i :
    (interpolate univ r f).eval (r i) = f i := eval_interpolate_at_node _ r.2.injOn (by simp)

/-- y has irreducible characteristic polynomial, ν ≠ 0, yᴴβy = νβ, and under each embedding of
the CM type all complex roots r of that polynomial satisfy r r̄ = ν. -/
def IsEllipticSimilitude (ν : ℚ) (y : GL n E) β := Irreducible y.1.charpoly ∧ ν ≠ 0 ∧ y.1ᴴ * β * y =
  (ν : E) • β ∧ ∀ᵉ (w) (r ∈ (y.1.charpoly.map (Φ w)).roots), r * star r = ν

/-- (x, y) has type ε: y has irreducible characteristic polynomial with complex roots satisfying
r r̄ = ν, and some β over E has yᴴβy = νβ, xᴴβx ∈ F and βp_w(y) positive definite at each
infinite w, p_w interpolating the signs ε_w at the numbered roots. -/
def HasSignType (ε : _ → n → ℤˣ) ν (y : GL n E) (F : Set _) (x : GL n (𝔸f E)) := ∃ β,
  IsEllipticSimilitude ν y β ∧ xᴴ * β.map (↑) * x.1 ∈ F ∧ ∀ w, (β.map (Φ w) *
  (interpolate univ (numberedRoots (Φ w) y.1.charpoly) (ε w ·)).aeval (y.1.map (Φ w))).PosDef

attribute [local grind] IsEllipticSimilitude Multiset.mem_map HasSignType roots_map_conjugate
  star_star
