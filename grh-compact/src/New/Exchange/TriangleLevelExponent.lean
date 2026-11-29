import Lib.ClassField.HeckeCharacter.LevelModulus
import New.Exchange.EqualRankValue
import New.Exchange.CharacterLiftNorm
import New.Rows.LineArithmetic
import New.Seesaw.PairTensorData

/-! Set-up for this proof: size bookkeeping for the data of this proof.

Also holds known results stated on this proof's data: Critical Hecke L-values of CM fields as
squared norms of theta lifts from U(1) (known result; see Lib.SiegelWeil.RallisInner.SharpData).

Also holds known results stated on this proof's data: Integral group-ring elements interpolating
twisted Hecke L-values, with norm relations (known result; see New.Selmer.ValueFamilies).

This file: Integrality of the lift; integral group-ring element interpolating tame twists of
L-values. Normalised squared norm of a character's theta lift is constant times Hecke L-value.
Exchange constant for a twist rewritten through L-value ratios and conductor norms. Spaces and
characters of the triangle of lifts. -/

open Circle Complex Finset Fintype LValueData Parameters LevelPlaces

variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}

/-- F(ϑ′) = Σ c_a ϑ′(u_a) for all tame ϑ′ with the modulus Q of ϑ, for finitely many points u_a
of U(1)(𝔸) and c_a integral at all l prime to Q. -/
def Data.TameChar.IsIntegralMeasure (F : D.TameChar → ℂ) :=
  ∃ (α : Type) (_ : Fintype α) (u c : α → _),
  (∀ a, c a ∈ integralAway ϑ.levelNorm) ∧ ∀ ϑ', ϑ'.Q = ϑ.Q → F ϑ' = ∑ a, c a * ϑ'.toAutChar.1 (u a)

/-- If F is an integral measure (`Data.TameChar.IsIntegralMeasure`) at the trivial tame character 1,
then
|ι F(1)| ≤ 1 for every prime l and every isomorphism ι from ℂ to the algebraic closure of
ℚ_l. -/
lemma Data.TameChar.IsIntegralMeasure.norm_apply_one_le {F l} [Fact l.Prime]
  (ι : ℂ ≃+* PadicAlgCl l) : (@one P D).IsIntegralMeasure F → ‖ι (F one)‖ ≤ 1 := fun ⟨_, _, _, _, a,
  b⟩ ↦ by simpa [b, twist_one_spec, ← map_sum] using!
    ((@embValRing l _ ⟨complexToCp ι⟩).sum_mem fun _ _ ↦
  a _ l (by simp [levelNorm, twist_one_spec]) (complexToCp ι))

namespace Data.Pair

instance {l} [D.HasLogUpper D.t l] : D.HasLogUpper p.z l := D.hasLogUpper_of_le p.7.2

variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)

attribute [local simp] intAlgPart denomBound finite_isChosen twist_one_spec Finset.prod_eq_zero_iff
  NeZero.ne mul_div_mul_left

/-- For a pair p = (ν, z) with z ≥ 2 there is A ≠ 0 such that `Data.Pair.intAlgPart` at every tame
character ϑ equals A·L(z, (νϑ)⁻¹), without Euler factors at the chosen places, the places of
Q(ϑ) and their conjugates. -/
lemma intAlgPart_eq_mul_L : ∃ A ≠ 0, ∀ ϑ, intAlgPart H ϑ =
  A * (p.ν * ϑ.toAutChar)⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z := by
  have h ϑ := (lValueData H ϑ).inner_trivialLift_self_eq_L H.1.symm H.2
  refine ⟨_, ?_,
    fun ϑ ↦ by simp_all [trivialLift, norm_smul, div_eq_iff, mul_pow, range_chosen, levelPlaces,
    ← ϑ.Q.prod_coe_sort, ← mul_assoc, -Fintype.card_pi]; dsimp +instances [levelPlaces, AuxPair.κ]⟩
  simpa [ne_of_gt, -Fintype.card_pi, H] using (h .one).1

/-- For a pair p, a tame character ϑ of modulus Q and a sign s = ±1, the ratio `Data.Pair.ratio` of
twisted to untwisted L-values at ϑ^s and Q is non-zero and real. -/
lemma ratio_ne_zero_and_real : let r := p.ratio ϑ s; r ≠ 0 ∧ star r =
    r := by simp (disch := simp [funext_iff] <;> grind [p.8 1, Pair]) [ratio,
  ((ϑ.4.zpow s).inv.mul p.hasWeight.inv).L_ne_zero, p.hasWeight.inv.L_ne_zero]

/-- The ratio ρ(ϑ) of the twisted to the untwisted L-value of the pair p = (ν, z) equals
`Data.Pair.intAlgPart` at ϑ divided by its value at the trivial twist. -/
lemma ratio_eq_intAlgPart_div : p.ratio ϑ = intAlgPart H ϑ / intAlgPart H .one :=
  (intAlgPart_eq_mul_L H).elim fun _ ⟨_, h⟩ ↦ by
    simpa [*, ratio] using congr((‖$(h ϑ) / $(h .one)‖ : ℂ)).symm

/-- For a pair p, an index set n fitting p and a tame character ϑ, the normalised value
`Data.Pair.intAlgPart` at ϑ is a non-zero complex number. -/
@[simp] lemma intAlgPart_ne_zero : intAlgPart H ϑ ≠ 0 := by grind [ratio_eq_intAlgPart_div H ϑ,
  ratio_ne_zero_and_real]

/-- For a pair (ν, z) with z ≥ 2 and every tame character ϑ, the form Ξ (`Data.Pair.trivialLift`)
lifted from the definite U(1) to the definite U(2z) with the character νϑ is non-zero. -/
@[simp] lemma trivialLift_ne_zero : trivialLift H ϑ ≠ 0 := by simpa using intAlgPart_ne_zero H ϑ

end Data.Pair

namespace Data

variable (p)

instance (D : Data P) (z) : NeZero (cond z D.b₁ 1) := z.rec .one D.instNeZeroNatB₁
