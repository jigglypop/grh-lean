import New.Seesaw.LatticeAndTorsionDefs
import Lib.Adelic.CuspForms.ClassReps
import Lib.ClassField.HeckeCharacter.SplittingCharOnU1
import Lib.Weil.DualPair.PairSplitting

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Calculus of finite combinations tracking support, denominator and size of conjugates. -/

open Finsupp Function
variable {α α' Z Z'} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z'] (v : α → Z)

/-- The statement that z = ∑ r(x) v(x) for some finitely supported r that is admissible
(`IsAdmissibleCoeffs`) for A, n, d, p, B. -/
def IsAdmissibleComb A n d p B z := ∃ r, IsAdmissibleCoeffs A n d p B r ∧ z = r.sum fun x ↦
  (· • v x)

namespace IsAdmissibleComb

variable {v A} {A' : Set α'} {n d p B z v' d' B' z' s} (h : IsAdmissibleComb v A n d p B z)
attribute [local simp] single_apply smul_smul smul_sum IsAdmissibleCoeffs.mk

lemma single x (hx : x ∈ A) : IsAdmissibleComb v A n d p 1 (v x) :=
  ⟨.single x 1, by simp_all [apply_ite]⟩

include h

lemma map (L : Z →ₗ[ℂ] Z') : IsAdmissibleComb (L ∘ v) A n d p B (L z) := h.imp (by simp_all [sum])

/-- Let z be a combination (`IsAdmissibleComb`) of the v x, x ∈ A, with coefficients integral
away from n up to the denominator d; l a prime not dividing n, ι : ℂ → ℂ_l. Then dz lies in
every module over ι⁻¹(𝒪_{ℂ_l}) containing all v x. -/
lemma smul_mem {l} [Fact l.Prime] [PadicPlace l] (hq : l.Coprime n) {M : Submodule embValRing Z}
    (hv : ∀ x ∈ A, v x ∈ M) : (d : ℂ) • z ∈ M := by
  obtain ⟨r, h, ⟨⟩⟩ := h
  simpa using! sum_mem (M.smul_mem ⟨_, h.2 _ l hq _⟩ ∘ hv · ∘ h.1 _)

omit h
