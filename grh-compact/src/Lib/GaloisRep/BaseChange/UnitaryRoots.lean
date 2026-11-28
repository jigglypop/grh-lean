import Lib.GaloisRep.BaseChange.BaseChangePlaces
import Lib.Adelic.Landherr.Landherr
import Lib.ClassField.Global.Avatars

/-! Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

Part of: Landherr's Hasse principle for hermitian forms; weak approximation for unitary groups
(known result; see Lib.Adelic.Landherr.Landherr).

This file: Hasse principle for norms in one CM field via reciprocity and Hasse's norm theorem.
Adelically split unitary cocycles split rationally (Landherr); normal matrices are semisimple.
Polynomial roots inverting the norm map; products of local matching pairs. -/

open Subgroup NumberField Algebra IntermediateField IsGalois ComplexEmbedding Finset
variable {E E' : Type} {L} [Field L] [NumberField L] [IsCMField L] [Field E] [Field E']
  [Algebra E L]

open Matrix Polynomial UniqueFactorizationMonoid Classical ComplexOrder Module Function U
variable {E E' n : Type} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E'] [IsGalois E E'] [Fintype n] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
  [Fact (finrank E E').Prime]

/-- A normal matrix over a CM field (one commuting with its conjugate transpose) is killed by
the radical of its characteristic polynomial. -/
@[simp] lemma aeval_radical_charpoly [IsCMField E]
    {M : Matrix n n E} [IsStarNormal M] : aeval M (radical
  M.charpoly) = 0 := have := Matrix.isNilpotent_trace_of_isNilpotent ((commute_conjTranspose_aeval M
    (w := radical M.charpoly).isNilpotent_mul_left
    ⟨_, by simpa [aeval_self_charpoly] using aeval_dvd M (Classical.choose_spec
    (exists_dvd_radical_self_pow M.charpoly_monic.ne_zero))⟩).map (Φ ofNonempty).mapMatrix)
  by simpa [conjTranspose_map _ (map_star_complex _), ← ext_iff,
    trace_conjTranspose_mul_self_eq_zero_iff]

include hσ

/-- For E'/E Galois of prime degree and σ ≠ 1 in its Galois group, every finite adele of E'
fixed by σ comes from a finite adele of E. -/
lemma adeleMap_galois_descent ⦃x⦄ (h : adeleMap σ x = x) : x ∈ (finAdeleIncl E E').range := by
  simp [↓mem_range_finAdeleIncl_iff, (bijective_pow_gal hσ).2.forall, ← adeleMap_gal_pow,
    iterate_fixed h]

omit hσ
variable {R S n : Type _} [CommRing R] [StarRing R] [Fintype n] {γ γ' a c : U (1 : Matrix n n R)}
  {σ : R →+* R} {z : Polynomial R} {w : Polynomial R} {p : ℕ} {u : R} {v : R} {D : Subgroup Rˣ}
  {x : Matrix n n R} {y : Matrix n n R} [CommRing S] [StarRing S] {hσ : ∀ x, σ _ = _}

instance : IsStarNormal γ.1.1 := ⟨by simp [commute_iff_eq, star, ← inv_val_eq_conjTranspose]⟩

attribute [local simp] mul_assoc mul_add conjTranspose_nonsing_inv map_aeval_matrix IsRootQuotient

lemma IsRootQuotient.mul : IsRootQuotient γ z x → IsRootQuotient γ w y → IsRootQuotient γ (z * w)
  (x * y) := by grind [(commute_conjTranspose_aeval γ.1.1).eq, conjTranspose_mul]

lemma IsMatchingPair.mul {A j K L f f' φ φ'} (h : IsMatchingPair (A := A) (n := n) hσ p u D j K f φ)
  (h' : IsMatchingPair hσ p v D j L f' φ') : u * v = 0 → u * u = u → v * v = v → star u = u →
  star v = v → IsMatchingPair hσ p (u + v) D j (K ⊓ L) (f * f') (φ *
  φ') := by intros; refine ⟨by simp +contextual [h.1, h'.1, -mul_assoc], fun P H e ↦ match h.2 P ?_
  e, h'.2 P ?_ e with | ⟨z, ⟨a, A⟩, a'⟩, ⟨w, ⟨b, B⟩, b'⟩ => ⟨z * w, ⟨by grind [congr($a * $b),
  smul_mul_smul], fun γ c ↦ ⟨by grind [mul_mem, det_mul], by
  convert (A γ c).2.mul (B γ c).2 <;> simp [twistedNorm_map_eq_prod, add_mul]
  match_scalars <;> grind⟩⟩, fun γ r
  _ hr ↦ by simp +contextual [a' γ r, b' γ r, *, by simpa [↓smul_smul, mul_sub, mul_comm, *] using
  congr((u • $hr, v • $hr, z * u • $b.symm, v • $a.symm * w))]⟩⟩ <;> revert H <;> gcongr <;> simp

