import Lib.Weil.Lift.Staircase

/-! Set-up for this proof: dictionaries between two encodings of the same objects.

Part of: Trading denominators at the level prime for a column operator (see
New.Columns.TwistedHeckeType).

This file: Abstract lift laws mod N; Gauss-sum Hecke operator slides through a chain of lifts.
Jointly invariant chain of lifts is a plain sum over tuples of classes. Translates with denominator
N on a pair rewritten as named data modulo N. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section

section


open Matrix Finset Function MulAction GeneralLinearGroup SemilocalField Valued WithZero MatMul Fint
  Ring
variable {E n n' : Type} [Field E] [CMType E] [WeilData E] {P S :
  Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [Fintype n'] (y : P → ZMod N)

/-- P is disjoint from its conjugate, each w in P has norm N and uniformiser N, and the places
dividing N are exactly those of P ∪ P̄. -/
class IsSplitLevel (P : Finset (FinPlace E)) (N : outParam ℕ) where
  star_notMem : ∀ w ∈ P, star w ∉ P
  q_eq : ∀ w ∈ P, w.q = N
  protected v_natCast : ∀ w ∈ P, v (N : LocField w) = exp (-1)
  natCast_mem_iff w : ↑N ∈ w.1 ↔ w ∈ P ∨ star w ∈ P

/-- For y in (ℤ/N)^P, the finite adele with component ỹ_w/N at w in P, ỹ_w the least
non-negative representative, and 0 at the other places. -/
def residueOverN {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} {N : ℕ}
    (y : P → ZMod N) := adeleOfLocal P fun w ↦ (y w).val / N

omit [WeilData E] [Fact N.Prime] in
@[simp] lemma residueOverN_apply w : residueOverN y w = if h : w ∈ P then ((y ⟨w, h⟩).val / N :
  LocField w) else 0 := rfl

namespace IsSplitLevel

variable (n S) in
/-- The element of GL_{n+1}(∏_{w∈P} E_w) equal to diag(1, …, 1, N) at the places of P lying in S
and to the identity at the others. -/
def diagN [Λ : IsSplitLevel P N] : GL (n ⊕ Unit) (LocProd P) :=
  diagGL (ite ·.isLeft 1 (MulEquiv.piUnits.symm fun w ↦ ite (↑w ∈ S) (.mk0 N NeZero.out) 1))

variable [Λ : IsSplitLevel P N] (π : Rep ℂ (GL (n ⊕ Unit) (LocProd P))) (π' :
  Rep ℂ (GL (n' ⊕ Unit) (LocProd P)))

/-- For w in P, a ring isomorphism from the residue field of E_w, which has prime order N, to
ℤ/N. -/
def residueEquiv (w : P) :=
  (ZMod.ringEquivOfPrime (ResField w.1) ‹Fact _›.1 (by simp [← card_ResField, ← Λ.q_eq w])).symm

/-- The ring homomorphism from the integral elements of ∏_{w∈P} E_w to (Z/N)^P reducing each
component to its residue field, identified with Z/N. -/
def reduction := RingHom.pi fun w ↦ (Λ.residueEquiv w).toRingHom.comp (residueAt w)

omit [WeilData E] in
lemma reduction_eq_iff {x c} : Λ.reduction x = c ↔ ∀ w, v ((x.1 w - (c w).val) /
  N) ≤ 1 := by simpa [funext_iff, reduction, Λ.v_natCast, div_le_iff₀, ← exp_add,
  ← lt_mul_exp_iff_le, ↓ZMod.natCast_zmod_val, -ZMod.natCast_val] using (forall_congr' fun w ↦
  (residueEquiv w).map_eq_zero_iff.trans (residueAt_eq_zero w (u := x - (c w).val)))

instance : IsLocalHom Λ.reduction := ⟨by simp [reduction, Pi.isUnit_iff]⟩

/-- The inclusion of GL_n(O) in GL_n(∏_{w∈P} E_w), with O the ring of integral elements. -/
abbrev inclGL {E n : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} [Fintype n] :=
  map (n := n) (O (F := LocProd P)).subtype

/-- Entrywise reduction modulo N: the homomorphism from GL_n(O) to GL_n((ℤ/N)^P), with O the
ring of integral elements of ∏_{w∈P} E_w. -/
abbrev reductionGL := map (n := n) Λ.reduction

/-- A chosen set-theoretic section of the reduction map GL_n(O) → GL_n((ℤ/N)^P). -/
abbrev liftGL := surjInv (GL_map_surjective (n := n) Λ.reduction fun y ↦ ⟨⟨(y · |>.val),
  fun _ _ ↦ _root_.natCast_mem ..⟩, by simp [reduction_eq_iff]⟩)

attribute [-simp] Subtype.forall Subtype.exists

/-- The invertible matrix u₀ of rank n + 1 over ∏_{w∈P} E_w that is diag(1, …, 1, N⁻¹) at every
place of P. -/
abbrev diagNInv := (Λ.diagN n P)⁻¹

/-- The value ψ_f(−ȷαᾱ y/N) for y in (ℤ/N)^P, with y/N the finite adele `residueOverN` y supported
on P. -/
def psiN := stdLattice.psi₀ E (-residueOverN y)

/-- The last standard basis vector (0, …, 0, 1) of length n + 1 over the ring (ℤ/N)^P. -/
abbrev lastBasisVector : n ⊕ Unit → P → ZMod N := Pi.single (.inr ()) 1

/-- Over a commutative ring R, every vector y of length n + 1 whose last entry is a unit is both
the last column and the last row of some k(y) in GL_{n+1}(R). -/
lemma exists_GL_last_col_and_row {R} [CommRing R] : ∃ k : _ → GL (n ⊕ _) R, ∀ y,
  IsUnit (y (.inr ())) → (k y).1.col (.inr
  ()) = y ∧ (k y).1.row (.inr ()) = y := ⟨fun y ↦ let C := updateCol 1 (.inr ()) y
  if h : IsUnit (y (.inr ())) then mk'' (h.unit⁻¹ • C * Cᵀ) (by simpa [C, ← cramer_apply]) else 1,
    by simp_all [funext_iff, mul_apply, ↓inv_smul_eq_iff, mul_comm]⟩

/-- The operator π(u₀) ∑_y `IsSplitLevel.psiN`(y_last) π(κ_y), over y mod N with unit last entry,
κ_y a chosen integral invertible matrix with last row and last column ≡ y. -/
def fourierOp := π.ρ diagNInv * ∑ y with IsUnit (y (.inr ())),
  psiN (y (.inr ())) • π.ρ (inclGL (liftGL (exists_GL_last_col_and_row.choose y)))

/-- The linear map sending a function f on matrices over (ℤ/N)^P to the function equal to f(S
mod N) on integral matrices S over ∏_{w∈P} E_w and 0 elsewhere. -/
@[simps! -isSimp] abbrev liftFn := liftIntegralFn (m := n') (n := n) Λ.reduction

seal liftIntegralFn

/-- The indicator function, on matrices S over ∏_{w∈P} E_w, of those S that are integral with
last row congruent to the last basis vector modulo N. -/
def lastRowDatum :=
  Λ.liftFn (n' := n' ⊕ _) (if · (.inr ()) = lastBasisVector (n := n) then 1 else 0)

/-- The indicator function, on matrices S over ∏_{w∈P} E_w, of those S that are integral with
last column congruent to y modulo N. -/
def lastColDatum y := Λ.liftFn fun T : Matrix n' (n ⊕ _) _ ↦ ite (Tᵀ (.inr ()) = y) 1 0

/-- Two rules for L: π'(b)L[f(b̄ · ā)]π(a) = L[f] for integral invertible a, b and functions f
of residues, and π'(u₀)L[𝐞] = γL[𝐛]π(u₀), 𝐞 = `IsSplitLevel.lastRowDatum`, 𝐛 =
`IsSplitLevel.lastColDatum` e₁. -/
structure LiftLaw (L :
  (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π →ₗ[ℂ] π') (γ : ℂ) where
  integral_equivariant a b f φ : π'.ρ (inclGL b) (L (liftFn (f <|
    (reductionGL b).1 * · * (reductionGL a).1)) (π.ρ (inclGL a) φ)) = L (liftFn f) φ
  diagNInv_law φ : π'.ρ diagNInv (L lastRowDatum φ) =
    γ • L (lastColDatum lastBasisVector) (π.ρ diagNInv φ)

variable {π} {π'} {φ : ↑π} {L : (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] ↑π →ₗ[ℂ] ↑π'}
  {γ : ℂ} (H : LiftLaw π π' L γ)

attribute [local simp] Units.smul_def smul_smul lastColDatum lastRowDatum fourierOp liftFn_apply
  mulVec_apply_eq_sum mul_apply_eq_vecMul

section

omit [WeilData E]

end

include H

omit H

end IsSplitLevel

open Pointwise TensorProduct
variable {E : Type} {M : Type _} [Field E] [CMType E] [AddCommGroup M] [Module ℚ M]
  [Module ℂ M] {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → _} {K : ∀ j, _}
  {φ : AlgForm (E := E) (n 0) κ (e 0)}
  (k : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j)) [∀ j, IsLevel (K j)]
  (a : ∀ j, Gf E (n j)) (Φ : ∀ j, _)

/-- The chain of j theta lifts with data Φ_0, …, Φ_{j−1}: the composite linear map from smooth
forms of stage 0 to smooth forms of stage j. -/
def chain := compUpTo (k · |>.lift (Φ _))

attribute [local simp] Kernel.lift_equivariant Kernel.ω_ω chain compUpTo

/-- Let φ be fixed by K_0 and a_i ∈ K_i for all i. Replacing each datum Φ_i by ω(a_i,
a_{i+1})Φ_i turns the value at φ of the chain of j lifts into its right translate by a_j. -/
lemma chain_equivariant (h : φ ∈ levelSpace (algFormRep ..) (K 0)) (a : ∀ j, K j) Φ j :
  chain k (fun j ↦ (k j).ω
  (a j, (a _).1) (Φ j)) j φ = algFormRep _ _ (a j).1 (chain k Φ j φ) := by induction j <;> simp_all

/-- The chain of p pairs of theta lifts, the i-th pair with datum Φ_i in S_{2i} ⊗ S_{2i+1}: a
linear map from forms of stage 0 to forms of stage 2p. -/
def chain₂ := compUpTo fun i ↦ TensorChain.liftInPairs (k · |>.lift) i (Φ i)

lemma exists_linear_chain_eq_pure j φ g : ∃ β : _ →ₗ[ℂ] _, ∀ Φ, (chain k Φ j φ).1 g =
  β (TensorChain.pure Φ j) := by use! (TensorChain.lift (k · |>.lift) φ j · |>.1 g) <;> simp

/-- Joint invariance: the tensor ∑_{x∈s} L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint
action of every tuple a with a_j ∈ K_j and a_j = 1 for j ≥ m. -/
def IsJointlyInvariant {X} m s (L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M) (Φ : X → ∀ j, _) := ∀ a :
    ∀ j, K j, (∀ j ≥ m, a j = 1) → ∀ β : _ →ₗ[ℂ] _, ∑ x ∈ s, L x (β (TensorChain.pure (fun j ↦
  (k j).ω (a j, a (j + 1)) (Φ x j)) m)) = ∑ x ∈ s, L x (β (TensorChain.pure (Φ x) m))

/-- A jointly invariant combination of chains at free levels, applied to a K_0-fixed φ and
evaluated at h, is a sum over tuples of classes of elements of A, provided A contains ∑ L_x
v_x whenever the v_x have a property P that φ has and the kernels propagate. -/
lemma IsJointlyInvariant.sum_chain_mem_nsmul {X m s L Φ} (H : IsJointlyInvariant k m s L Φ) (fr :
  ∀ j < m, ∀ g, classAut stdRatPoints (K j) g = ⊥) (hφ : φ ∈ levelSpace (algFormRep ..) (K 0)) (P :
  ∀ j, _ → _ → Prop) (hs : ∀ x ∈ s, ∀ j < m, ∀ g h v, P j g v → P _ h ((k j).jetMatrix ((k j).ω (g,
  h) (Φ x j)) v)) (hB : ∀ g, P 0 g (φ.1 g)) {h} {A : Set M} (hL : ∀ β : _ →ₗ[ℂ] _,
  let v (x : X) := β (TensorChain.pure (Φ x) m); (∀ x ∈ s, P m h (v x)) → ∑ x ∈ s, L x (v x) ∈ A) :
  ∑ x ∈ s, L x ((chain k (Φ x) m φ).1 h) ∈ (∏ j ∈ .range m, Nat.card (StdClasses (K j))) • A := by
  choose B hb using exists_linear_chain_eq_pure k
  induction' m with j ih; simpa [← hb, *] using hL (B 0 φ h)
  let T g β : TensorChain S j.succ →ₗ[ℂ] _ :=
    TensorProduct.lift ((k j).jetMatrix.compl₁₂ ((k j).ω (g, h)) β)
  have (g) β f : T g β (TensorChain.pure f _) = _ := TensorProduct.lift.tmul _ (TensorChain.pure ..)
  erw [Finset.prod_range_succ, mul_nsmul, ← classIntegral_sum _ (L · |>.toAddMonoidHom) (fun _ ↦ 1)
    (by simp) (by tauto)]
  refine classIntegral_mem_nsmul ?_ (fun a ha g ↦ ?_) fun _ ↦ ih (L := (L · ∘ₗ _)) (fun a _ β ↦ by
    simpa [*] using H a (by bound) (T ..)) ?_ ?_ fun β _ ↦ hL (T ..) ?_ <;> try tauto
  simpa [*, ← hb, ↓chain_equivariant] using
    H (Pi.mulSingle j ⟨a, ha⟩) (by simp_all [ne_of_gt]) (T g (B j φ g))

end

open Matrix GeneralLinearGroup Fintype WeilData Finset Gf stdLattice Space ContinuousLinearMap
  SemilocalField NeZero

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] {m : Type} [Fintype m]

omit [WeilData E] in
@[simp] lemma scalarFin_atPlace ν (w : FinPlace E) : ((scalarFin n ν).atPlace w).1 =
  diagonal fun _ ↦ ν.1 w := diagonal_map rfl

variable (n n' P N m) in
/-- The operator τ_N = ∑_y ϱ_f(−y/N as last column) ⊗ ϱ_f(−ȳ/N as last row) on finite data of
two consecutive Hom spaces, y over n'-vectors of residues mod N at P. -/
def translateSum := ∑ y : n' → P → ZMod N, TensorProduct.map (((stdSpace E (n ⊕ Unit)).hom
  (stdSpace ..)).heisFinPart fun p ↦ ite p.2.isRight (-residueOverN (y p.1)) 0) (((stdSpace ..).hom
  (stdSpace E (m ⊕ Unit))).heisFinPart fun p ↦ ite p.1.isRight (-star (residueOverN (y p.2))) 0)

/-- The projection `Space.projOn` on the vectors that are vacua above S, restricted to an
endomorphism of the finite part `Space.finitePart` of 𝒮(V). -/
abbrev Space.projOnFinPart {s} (V : Space E n s) S := (V.projOn S).1.restrict fun _ ↦
  projOn_mem_finitePart

namespace IsSplitLevel

/-- For a Hecke character χ, the character g ↦ ∏_{w∈P} χ_w(det g_w) |det g_w|^(−k/2) of
GL_n(∏_{w∈P} E_w), with values in ℂ^×. -/
def detCharAt χ (k : ℕ) := (localChar P χ (-k)).toUnitHom.comp (det (n := n))

variable [h : IsSplitLevel P N] (g : GL n (LocProd P))

attribute [local simp] mem_O_locProd idem_mul_mem_Ô detCharAt idem_apply ne dotProduct mul_sum

/-- The homomorphism GL_n(∏_{w∈P} E_w) → finite adelic unitary group placing the w-component of
a matrix at the split place w, for each w in P. -/
def embedGL : GL n (LocProd P) →* Gf E n :=
  (atSplits star_notMem).comp (.pi (map <| Pi.evalRingHom _ ·))

omit [WeilData E] [Fact N.Prime] in
@[simp] lemma atPlaces_embedGL : atPlaces P (embedGL g) =
  g := by ext : 3; apply congr($(atPlace_atSplits star_notMem ..) _ _)

include h

section

omit [WeilData E] [Fact N.Prime]

lemma natCast_mem : ∀ w ∈ P, ↑N ∈ w.1 := by simp_all [h.4]

end

omit [WeilData E] in
lemma reduction_eq_iff_idem_mul_mem {x c u} (e : x.1 = evalPlaces P (N * u)) : reduction x = c ↔
  idem P * (u - residueOverN c) ∈ Ô E := by simp_all [reduction_eq_iff, sub_div]

variable (f : Matrix n' n _ → ℂ) (a b : AutChar E)

omit [WeilData E] in
lemma liftFn_eq_residueDatum : h.liftFn f ∘ (vecToMat · |>.map (evalPlaces _)) = residueDatum _
    fun T ↦ f (of fun i j w ↦ residueEquiv w (T w i j)) := funext fun x ↦ .symm (dite_congr
  (by simp; tauto) (by congr!; exact congrArg _ (dite_eq_left _)) (by simp))

instance isSchwartzBruhat_liftFn : IsSchwartzBruhat P (h.liftFn f ∘ (vecToMat · |>.map
  (evalPlaces _))) := by simpa [liftFn_eq_residueDatum] using
  isSchwartzBruhat_residueDatum (w := fun w : P ↦ w.1) _ (by grind [star_notMem])


