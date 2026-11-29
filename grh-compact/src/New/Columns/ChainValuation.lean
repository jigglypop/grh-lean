import New.Trace.GoodIdempotent
import New.Columns.JetExponentBound
import New.Rows.MemberKernels

/-! Also holds known results stated on this proof's data: Integral group-ring elements interpolating
twisted Hecke L-values, with norm relations (known result; see New.Selmer.ValueFamilies).

Part of: Short columns span; size of all conjugates of the chain (see New.Columns.LocalStatement).

This file: Determinant theta class sum: twist-free expansion and norm relation on adding a place.
Short integral algebraic forms span; ramified columns have nearly full dimension. Record of a good
finite datum: support, integrality, invariance, shape at N. The chain as a sum over classes;
good data are standard at p. Valuation gains of single lifts add along the chain with modified
data. -/
seal Finset.univ Finset.sum Finset.prod

open Module Finset Fintype Matrix MvPolynomial NumberField Representation Space Submodule Valued

variable {E : Type} (n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] (α : AutChar E) (c :
  NumberField.InfinitePlace E → ℕ) (𝔪 : Modulus E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)

variable {n α c 𝔪 ψ}

variable {E n : Type} [Field E] [CMType E] [Fintype n] {κ} {e :
  InfinitePlace E → ℤ} {P} (D : Data P) {j : ℕ} (w :
  D.piPlaces) {K} [IsLevel (E := E) (n := n) K] (ϑ)

/-- The representation of the norm-one finite adeles, acting by translation by scalar matrices,
on algebraic forms of weight (κ, e) on which J acts through χ. -/
noncomputable def algFormCentralRep {J χ} := subrepresentation ((algFormRep ..).comp (scalarFin n))
    (levelSpace (algFormRep κ e) J χ) fun _ _ ↦
  (map_mem_levelSpace_of_commute · fun _ ↦ (commute_scalarFin _).symm.map _)

namespace Data

/-- For a prime w dividing π there is an integral norm-one finite adele ν, equal to 1 at all
places other than w and w̄, such that every i with ν_w^i ≡ 1 modulo w is divisible by N −
1. -/
lemma exists_centralGen : ∃ ν : unitary _, (ν.1 ∈ Ô _ ∧ ∀ u ≠ w.1, star u ≠ w → ν.1 u = 1) ∧ ∀ i,
  v (ν.1 w ^ i - 1) < 1 → D.N - 1 ∣ i := ((LocInt _).surjective_unitGroupToResidueFieldUnits
  |>.exists.1 (@IsCyclic.exists_ofOrder_eq_natCard (ResField w.1)ˣ _ _)).elim fun x h ↦
  ⟨divStar (locIdele w x), by
  simp +contextual [coe_divStar, ← map_inv, mem_Ô, ← card_ResField, mem_idelesUnitOff.1
    (locIdele_mem_idelesUnitOff (S := ∅) _), (v.mem_unitGroup_iff ..).1 x.2,
    ← D.isSplitLevel_piPlaces.2 w, ← Nat.card_units,
    ← h, (ne_of_mem_of_not_mem _ (D.isSplitLevel_piPlaces.star_notMem _ w.2)).symm]
  use fun i b ↦ orderOf_dvd_of_pow_eq_one (Units.ext (residue_eq_iff_valuation_sub_lt_one.2 b))⟩

/-- A chosen integral norm-one finite adele, equal to 1 away from w and w̄, whose w-component
has order divisible by N − 1 (so generates the units) modulo w (`Data.exists_centralGen`). -/
noncomputable def centralGen := (D.exists_centralGen w).choose

/-- The representation of the norm-one finite adeles U(1)(𝔸_f) on columns, by right translation
by scalar matrices. -/
noncomputable def centralRep : Representation ℂ (unitary (𝔸f D.E)) D.Column := algFormCentralRep

/-- For a set s of primes dividing π, the operator ∏_{w∈s}(1 − z_w) on columns, z_w the
translation by the scalar `Data.centralGen` at w. -/
noncomputable def ramifyingOp s :=
  D.centralRep.asAlgebraHom (∏ w ∈ s, (1 - .of _ _ (D.centralGen w)))

/-- The ramified columns: the image on columns of ∏_{w∣π}(1 − z_w), z_w the translation by the
scalar `Data.centralGen` at w. -/
noncomputable def ramifiedColumns := (D.ramifyingOp univ).range

variable [Fact j.Prime] {Ψ : Data.Translations (P := P) (D := D) →₀ ℂ} (D' : Data P) {D : Data P}
  {p : ℕ} [Fact p.Prime] [PadicPlace p] {ϑ : D.Twist} {Ψ : Data.Translations (P := P) (D := D) →₀ ℂ}

/-- The sum over y mod N at the places dividing π of v_{2i} translated by last column −y/N, tensored
with v_{2i+1} translated by last row −conj(y/N) (`translateSum`). -/
noncomputable def pairTranslates (v : ∀ j, (homX j).finitePart) i :=
  translateSum _ _ D.piPlaces D.N _ (v (2 * i) ⊗ₜ v _)

/-- The tuples t such that, at each place w not dividing q, all entries of `piG`·t_k are integral,
so t_k itself is integral at w unless w or w̄ divides `Data.piGBar`. -/
def admissibleTranslations q := {t : D.Translations | ∀ k, t k ∈ translations _ q (star D.piGBar)}

/-- Ψ is a finite combination of tuples in `Data.admissibleTranslations` for q = N∏_{w∈Q} Nw, with
coefficients integral away from ∏ Nw, of total size at most exp(x^60) if Q is empty, jointly
invariant, whose chain of 2(ϱ+1) lifts equals the paired chain with data `Data.pairTranslates` of
the projections `Space.projOnFinPart`. -/
structure IsGoodDatum (ϑ : D.Twist) (Ψ) extends IsAdmissibleCoeffs
  (admissibleTranslations (ϑ.levelNorm * D.N)) ϑ.levelNorm 1 (ϑ.Q = ∅) (.exp (D.x ^ 60)) Ψ where
  joint_invariant : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support (Ψ · • .id) translateDatum
  chain_at_N φ : chainComb ϑ Ψ translateDatum _ φ = Ψ.sum fun x ↦ (· • chain₂ (D.liftKernel ϑ)
    (D.pairTranslates (projOnFinPart _ D.piPlaces <| D.translateDatum x ·)) (D.ϱ + 1) φ)

/-- The chain is a plain sum. Let ∑Ψ(x)⊗Φ_x be jointly invariant, each kernel multiply sizes N_j
by at most r_j ≥ 0, N_0(φ) ≤ B. Then ∑Ψ(x)·chain(Φ_x)φ(g) = ∑_i∑_x Ψ(x)β_i(⊗Φ_x), β_i
linear, one per tuple of classes, N_m(β_i(⊗Φ_x)) ≤ B∏r_j. -/
lemma exists_chain_eq_sum {Φ} (H : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support (Ψ · • .id) Φ)
  (N : ∀ _, _ → _ → ℝ) {r} (hr : ∀ j, 0 ≤ r j) (hs : ∀ x ∈ Ψ.support, ∀ j < D.m, ∀ g h v,
  N _ h ((D.liftKernel ϑ j).jetMatrix ((D.liftKernel ϑ j).ω (g, h) (Φ x j)) v) ≤ r j * N j g v) {φ :
  D.Column} {B} (hB : ∀ g, N 0 g (φ.1.1 g) ≤ B) g : ∃ β : Fin (∏ j ∈ range D.m, .card (StdClasses
  (D.columnLevel j))) → _ →ₗ[ℂ] _, (∀ i, ∀ x ∈ Ψ.support, N _ g (β i (TensorChain.pure (Φ x) _)) ≤
  (range D.m).prod r * B) ∧ ∑ i, ∑ x ∈ Ψ.support, Ψ x • β i (TensorChain.pure (Φ x) D.m) =
  (chainComb ϑ Ψ Φ D.m φ).1 g := by simpa [Finsupp.sum, ↓Set.mem_nsmul_iff_sum,
  Set.image, Classical.skolem, forall_and, ← _root_.funext_iff] using!
  (H.sum_chain_mem_nsmul _ (fun j h ↦ D.classAut_eq_bot_of_le_chosenLevel
  inf_le_left (by grind [card_X, D.n_mono h.le])) φ.2 (fun j ↦ (N j · · ≤ (range j).prod r * B))
  (by intros; grw [hs, prod_range_succ_comm, mul_assoc] <;> bound) (by simpa) (Set.mapsTo_image ..))

