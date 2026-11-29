import New.Selmer.Corepresentable
import New.Rows.RealMatching
import Lib.ClassField.HeckeCharacter.LevelModulus
import New.Exchange.EqualRankValue
import New.Selmer.AptTupleDefs

/-! Set-up for this proof: general results applied to the objects of this proof.

Also holds known results stated on this proof's data: Integral group-ring elements interpolating
twisted Hecke L-values, with norm relations. Source: N. Katz, p-adic L-functions for CM fields,
Invent. Math. 49 (1978); construction as theta elements: Bertolini, Darmon, Invent. Math. 126
(1996), adelic form Chida, Hsieh, J. reine angew. Math. 741 (2018); Euler factor: Tamagawa, Ann. of
Math. 77 (1963). Form here: Tame anticyclotomic twists of a fixed modulus, integral at all primes
away from it at once. At integers from 2 on the element is the squared norm of a theta lift from
U(1); at 1 it is a theta period on U(2) times its conjugate and gives the squared value. Adding a
place multiplies by Euler factors.

This file: Group-ring interpolation of twisted Hecke values, carried to the Galois side as
families. -/

open AutChar AlgHeckeChar Complex Data Finset HeckeChar Matrix

variable {P} {D : Data P} {ℓ} [ThePrime ℓ]

lemma coprime_q_of_isAuxiliary {I} (c : IsAuxiliary (badPlaces D ℓ) I) :
    ℓ.Coprime (∏ w ∈ I, w.q) ∧ (D.gProd * D.N).Coprime (∏ w ∈ I, w.q) := Nat.coprime_mul_iff_left.1
    (.symm (.prod_left fun w h ↦ (c w h).2.1.coprime_iff_not_dvd.2 ((c w h).1 <| by
    simpa [badPlaces] using w.1.mem_of_dvd ·.natCast w.1.absNorm_mem)))

/-- A weight-zero character χ whose tame part is trivial off an auxiliary set I, regarded as a
tame character (`Data.TameChar`) for D with set of places Q = I. -/
@[simp] noncomputable def tameCharOfAuxiliary I (c : IsAuxiliary (badPlaces D ℓ) I) (χ :
  tameChars I) : D.TameChar := ⟨_, I, _, χ.2.1, χ.2.2, by grind, (coprime_q_of_isAuxiliary c).2⟩

