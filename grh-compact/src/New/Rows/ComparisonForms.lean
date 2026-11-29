import New.Rows.RowVolume
import New.Filling.FillingTheorem
import New.Rows.CartanIntegrality

/-! Integral comparison forms seeing the twist through one number. There are forms on a definite unitary group, integral off the twist's conductor, short when untwisted and orthogonal as the congruence bound requires, whose descents to U(W_j) detect all good forms and see the twist only through one number made of Hecke L-values, and they cancel a lift's unknown volume. Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in low rank. Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of Petersson norms, 2006. -/

noncomputable section


open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory LinearMap
  Fintype LevelPlaces AuxPair
variable {P} {D : Data P} (j : D.LiftIndex)
seal Subgroup.one levelSpace weylGauge

/-- The value space of forms on V°: complex functions on the chosen standard fillings of shape
k⁻ of the j-th auxiliary pair, later normed by their Gram matrix. -/
@[implicit_reducible] def SmallFormValues :=
  WeylIndex D.SmallIndex (untwistedAuxPair j).colsMinus → ℂ

instance : NormedAddCommGroup (SmallFormValues j) := Matrix.toNormedAddCommGroup _ weylGram_posDef

instance : InnerProductSpace ℂ (SmallFormValues j) := .ofCore (F := _ → ℂ) _

instance : Module.Finite ℂ (SmallFormValues j) := .pi

/-- The space of tables: families of coordinate vectors of weight k⁻ on V°, indexed by a choice
in `Data.MemberIndex` and a class of the principal level ϖ². -/
abbrev Data.Tables := PiLp 2 fun _ : MemberIndex j × D.SmallClasses ↦ SmallFormValues j

variable (ϑ : D.Twist)

/-- The splitting V_j = V″ ⊕ V° as a datum `DividedSplitting` for the pair (W_j, V_j) twisted by ϑ,
with 3m chosen coordinates of V″. -/
def splittingV : DividedSplitting (BigIndex j) D.SmallIndex D.CarrierIndex (D.auxPair ϑ j)
  inl := have := rank_bounds_card_bigIndex j; ⟨.trans (.sumComm ..) (.trans
    (.sumAssoc ..) (.sumCongr 1 (equivFinOfCardEq (by simp [*]; lia)))), by tauto, inl.trans inl,
    (nonempty_of_card_le (by simp; lia)).some, by
    simp [HasColumnsBelow, schurDetExp, FitsRanks, funext_iff, *]; grind [auxPair]⟩

/-- The level J_s (`rowFixingLevel`, rows s and ϖ·1) on V″ is free: the stabiliser in the rational
unitary group of every coset gJ_s is trivial. -/
lemma classAut_rowFixingLevel_eq_bot s : ∀ g, classAut (stdSpace ..).embFin.range
  (rowFixingLevel _ ((splittingV j ϑ).stackOverGenScalar s) (splittingV j ϑ).fixedEmb) g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel (rowFixingLevel_le_levelOf ..)
  (by grind [rank_bounds_card_bigIndex j])

/-- For a choice i, a chosen lattice satisfying `DividedSplitting.IsGlued` for the untwisted
splitting and the matrix of i, read as a lattice for ϑ; its point γ is independent of ϑ. -/
def glueLattice (i : MemberIndex j) : {L // (splittingV j ϑ).IsGlued i.1 L} :=
  have H := (splittingV j 1).exists_isGlued _; ⟨{H.choose with}, {H.choose_spec with}⟩

/-- A chosen nonzero c such that the complex conjugates of the vectors c·`Data.lineMultiplier` have
gauge ≤ 1 at primes coprime to the twist, and squared norm ≤ exp(rB₀) under each automorphism of ℂ
when Q is empty. -/
def lineScale := Classical.indefiniteDescription _ (lineMultiplier_integral_and_small j)

attribute [local simp] apply_eq_evalForm map_classSum levelOf_le_Kf classSum
attribute [-simp] star_smul sum_ite_irrel ite_smul Sum.elim_inl isUnit_map_iff

set_option backward.isDefEq.respectTransparency false in
/-- The linear map sending a table ζ to g^loss ∑_{(i,c)} of the class sum over h, level
`rowFixingLevel`, of the point forms `DividedSplitting.productForm` of conj(β₁·yQ_i(h))·ζ(i, c)
(β₁ = `lineScale`, yQ_i = `Data.lineMultiplier` ϑ j i, g = `Data.gProd`, loss =
`DividedSplitting.loss`) at
(h, c). -/
@[simps -isSimp] def comparisonForm : Tables j →ₗ[ℂ] (D.auxPair ϑ j).FormV where
  toFun ζ := (D.gProd ^ (splittingV j ϑ).loss : ℂ) • ∑ b, stdClassSum (rowFixingLevel _ ((splittingV
    j ϑ).stackOverGenScalar b.1.1) (splittingV j ϑ).fixedEmb) fun h ↦ (splittingV j ϑ).productForm
    (glueLattice j ϑ b.1) (h, b.2.out) (star ((lineScale j).1 • lineMultiplier ϑ j b.1 h)) (ζ b)
  map_add' := by simp [↓classAut_rowFixingLevel_eq_bot]
  map_smul' a := by simp [↓classAut_rowFixingLevel_eq_bot, smul_comm a, ← smul_sum]

