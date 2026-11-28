import New.Exchange.ExchangeTheorem
import New.Exchange.CharacterLiftNorm
import New.Columns.SizeEstimates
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

/-- Let the twists θ(ι) satisfy `Data.IsFitFamily`. If y has height at most c ≤ c' (`HeightLe`) and
each non-zero y'(ι) is y(ι) times an integer power of the norm of the modulus of θ(ι), then y' has
height at most c'. -/
lemma IsFitFamily.heightLe_of_eq_zpow_mul {c c' y y' θ} (o : D.IsFitFamily θ) (h :
  HeightLe c y) (hc : c ≤ c') (hy : ∀ ι, y' ι ≠ 0 → ∃ k : ℤ, y' ι = (θ ι).levelNorm ^ k * y ι) :
  HeightLe c' y' := h.mono hc fun ι ↦
  (not_or_of_imp (hy ι)).elim (by aesop) (by simp_all [(o.1 ι).norm_natCast_eq_one, -Nat.cast_prod])

variable (p)

/-- The pair with the same character as p whose point is z clamped to the interval from 1 to the
point of p. -/
def Pair.lowerPoint z :=
  {p with z := 1 ⊔ z ⊓ p.z, z_mem := by grind [Pair], le_c := by grind [Pair, le_c]}

/-- Let Π be `lValueProd`, (ν, z) a pair, ϑ tame of modulus Q, s = ±1. Then Π(z) for (νϑ^s)⁻¹
away from the chosen places and Q is N(Q)^{z²} times Π(z) for ν⁻¹ away from the chosen
places times ∏_{1≤z'≤z} ρ_{z'}², ρ_{z'} the L-value ratio `Data.Pair.ratio`. -/
lemma Pair.lValueProd_eq (s : ℤˣ) (ϑ : D.TameChar) :
  lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) (p.ν * ϑ.toAutChar ^ s.1)⁻¹ p.z = ϑ.levelNorm ^ p.z ^ 2 *
  (lValueProd {w | D.IsChosen w} p.ν⁻¹ p.z * ∏ z ∈ .Icc 1 p.z, (p.lowerPoint z).ratio ϑ s ^ 2) :=
  by rw [lValueProd, lValueProd, finprod_mem_union, finprod_mem_coe_finset, Nat.mul_comm]
     push_cast [mul_pow, mul_assoc, ← prod_mul_distrib]; congr!
     cases (p.lowerPoint ‹_›).ratio_ne_zero_and_real ϑ s
     repeat simp_all [ratio, lowerPoint, field, Set.disjoint_right, IsChosen,
       levelNorm_mem_and_notMem_of_mem_Q _ ϑ, ↓finite_isChosen]

instance (D : Data P) (z) : NeZero (cond z D.b₁ 1) := z.rec .one D.instNeZeroNatB₁
