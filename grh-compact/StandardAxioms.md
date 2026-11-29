# Axioms of this branch

Stage: commit 2, disjoint bottlenecks of src/Lib and src/New.

This branch replaces the proofs of the declarations listed below by `axiom` declarations with the same statements, then deletes every declaration that the five theorems of `src/Main.lean` no longer reach. Structures, classes, inductive types, instances and declarations with automation attributes (`simp`, `ext`, `norm_cast`, `fun_prop`, `grind`, …) were kept even when unreachable.

The file name follows the request that produced the branch; not every entry is a standard result. The repository divides its code into `src/Lib`, "background results, classed as known in the literature, that Mathlib lacks", and `src/New`, "the set-up and the steps of the argument" (README). Each entry below says which side it comes from.

- 21 axioms from `src/Lib`.
- 15 axioms from `src/New`.

The `src/New` axioms are steps of the argument itself, among them the main theorems of the proof. With them in place this edition does not show that GRH follows from known results; it shows how the proof depends on the listed statements.

## How the axioms were chosen

The dependency graph was read from the compiled `.olean` files and the `.ilean` reference data of the unmodified build. Each theorem was split into a statement node and a proof node. A dominator tree was computed from the five theorems of `src/Main.lean` together with the kept declarations above. A theorem was axiomatized when its proof was the only route to at least 100 lines of code (a "disjoint bottleneck"). The selection was then repeated on the reduced graph, so that code shared by two proofs is counted once both proofs are cut.

Lean creates some constants in the first module that needs them, inside the declaration being elaborated: equation lemmas (`f.eq_1`, `f.eq_def`), congruence lemmas (`f.congr_simp`), the auxiliary forms of simp lemmas (`h._simp_1`), match splitters. Later modules reuse the copy they import. If the declaration that created a copy is deleted, the next user creates it again, and the auxiliary constants of that user are numbered differently, so its proof term changes. The graph therefore also links every use of such a constant to the declaration that created each copy the user can see, and the creator of `h._simp_N` to the creators of the visible `h._simp_j`, j < N. A creator found only through the text of a proof is linked through that proof. Where no creator could be found, a use keeps the whole module. A proof that a kept declaration needs in this way is never axiomatized.

## How the statements were checked

`axiom` and `theorem` do not take section variables in the same way. An axiom takes only the variables its statement mentions, while a theorem also takes `include`d hypotheses and the instance arguments it needs. Copying the statement text could therefore produce a stronger axiom. Each axiom text was checked in Lean twice:

1. Before editing, the candidate text was elaborated next to the original theorem, in the original scope, with the package options. It was compared with the original statement by `Expr.eqv` (alpha-equivalence), equality of universe parameters, and a fingerprint of binder annotations. A declaration was axiomatized only if all three matched. Declarations without such a text keep their proofs and are listed at the end.
2. After the build, a Lean script read the `.olean` files of the original build and of this build with `readModuleData`. It compared them module by module, so that a constant copied into several modules is compared with its own copy.

- Axioms checked: 36 of 36 (type `Expr.eqv`, universe parameters equal, binder annotations equal).
- Other declarations compared and unchanged: 33409 (same kind and type; definitions also same value). Definitions whose value changed: 0. Problems (kind or type changed, axiom mismatch): 0.
- `src/New`, `src/Main.lean`, `src/Statements.lean`: 8090 constants, among them 6516 theorems. Proofs that differ from the original (`Expr.eqv`): 0. Types, values or proofs that differ with binder names and annotations compared (`Expr.equal`): 11. Constants that the original modules did not have: 0.
- `src/Lib`: proofs of kept theorems that differ from the original: 0; constants that the original modules did not have: 0.
- Declarations deleted: 18827 (constants, including generated ones), and 113 files.

Every axiom is therefore a theorem of the unmodified repository, with the same statement. The axioms are consistent relative to that repository.

The 11 entries that differ under `Expr.equal` differ only in binder names: 8 constants were compared binder by binder. Every differing name is a hygienic name (`…._@…_hygCtx._hyg.N`) on both sides, and the name on this branch is a binder name of an axiom statement. An axiom statement is elaborated anew from its text, so its anonymous binders get new hygienic names, and terms built from the statement inherit them. The kernel does not see binder names: these terms are alpha-equivalent (`Expr.eqv`) to the originals.

2 proofs differ from the originals only in metadata (`mdata`): `Data.legDescents.eq_def`, `Level.weightedSquareSum._unary.eq_def`. They are equation lemmas of recursive definitions; their proofs record the syntax of the recursive call with its position in the file (`_recApp`), and the files were shortened above them. Without metadata the proofs are alpha-equivalent to the originals, and the kernel ignores metadata.

`#print axioms` (via `Lean.collectAxioms`):

- `riemannHypothesis`: `propext`, `Classical.choice`, `Quot.sound` and 11 of the axioms below; `sorryAx`: no; unexpected axioms: none.
- `riemannZeta_eq_zero_re`: `propext`, `Classical.choice`, `Quot.sound` and 11 of the axioms below; `sorryAx`: no; unexpected axioms: none.
- `LFunction_ne_zero_of_half_lt_re`: `propext`, `Classical.choice`, `Quot.sound` and 11 of the axioms below; `sorryAx`: no; unexpected axioms: none.
- `LFunction_eq_zero_re`: `propext`, `Classical.choice`, `Quot.sound` and 11 of the axioms below; `sorryAx`: no; unexpected axioms: none.
- `LFunction_eq_zero_re_of_isPrimitive`: `propext`, `Classical.choice`, `Quot.sound` and 11 of the axioms below; `sorryAx`: no; unexpected axioms: none.

25 of the axioms below are not used by the five theorems: `Model.exists_galois_rep`, `exists_kolyvagin_cocycles`, `integral_tail_le`, `exists_near_max`, `exists_branching_matrix`, `exists_rep_span_diagonal`, `exists_quadratic_step`, `sphericalCompat_of_odd`, `finite_padic_cohomology`, `avatarCompatAt_of_type_eq_zero`, `exists_model`, `nonempty_universalFamily`, `exists_occursInWeight`, `exists_pel`, `LineBundle.IsProjEmbedding.nonempty_uniformisation`, `siegel_weil`, `isSharp_modDatum`, `exists_isEquivariantLift`, `IsEquivariantLift.apply_stdColDatum_eq_zero`, `Data.exists_isTriangle`, `RealPlaceSizes.haarRatio_spec`, `Gauge.lintegral_selfNorm_le`, `Gauge.formMajorant_sq_le`, `carrierForm_spec`, `Data.seesaw`. They are axioms because declarations that the branch keeps for other reasons (instances, simp lemmas and other automation, or proofs that create constants that kept proofs use) use their statements.

## List

"Solo" is the number of code lines (non-blank, non-comment) that only this proof needed when it was selected. "Restore" is what restoring this one proof would add back with all other axioms in place.

| # | axiom | original file:line | area | "Known result" in its docs | solo | restore |
|---|---|---|---|---|---|---|
| 1 | `Space.IsForm.norm_le_of_firstMinimum_lt` | `src/Lib/Adelic/CuspForms/CuspStep.lean:75` | Lib | yes | 121 | 166 |
| 2 | `Model.exists_galois_rep` | `src/Lib/Cohomology/PointClass/GaloisRep.lean:218` | Lib | yes | 2825 | 5077 |
| 3 | `exists_kolyvagin_cocycles` | `src/Lib/Cyclotomic/Kolyvagin/ComponentBound.lean:57` | Lib | yes | 116 | 116 |
| 4 | `integral_tail_le` | `src/Lib/DiscreteSeries/FlenstedJensen/TailBounds.lean:57` | Lib | no | 117 | 117 |
| 5 | `exists_near_max` | `src/Lib/DiscreteSeries/Holomorphic/NearMaximum.lean:22` | Lib | yes | 140 | 319 |
| 6 | `exists_branching_matrix` | `src/Lib/GLn/Branching/Branching.lean:224` | Lib | yes | 128 | 146 |
| 7 | `exists_rep_span_diagonal` | `src/Lib/GaloisRep/Division/MultiplicityFreeSum.lean:182` | Lib | no | 624 | 849 |
| 8 | `exists_quadratic_step` | `src/Lib/GaloisRep/Main/AttachedDeterminant.lean:121` | Lib | yes | 102 | 102 |
| 9 | `sphericalCompat_of_odd` | `src/Lib/GaloisRep/Main/AvatarCompatibility.lean:104` | Lib | yes | 327 | 1881 |
| 10 | `finite_padic_cohomology` | `src/Lib/PadicComparison/CrystallineFrobenius/CrystallineCohomology.lean:46` | Lib | yes | 2224 | 2227 |
| 11 | `avatarCompatAt_of_type_eq_zero` | `src/Lib/PadicHodge/Characters/LocalCharacters.lean:60` | Lib | yes | 303 | 306 |
| 12 | `IsAppellHumbert.finrank_sq_eq_relIndex` | `src/Lib/Shimura/ComplexTheta/ThetaDimension.lean:143` | Lib | yes | 101 | 101 |
| 13 | `exists_model` | `src/Lib/Shimura/IntegralModel/ModelExistence.lean:21` | Lib | yes | 349 | 1319 |
| 14 | `nonempty_universalFamily` | `src/Lib/Shimura/ThetaModuli/UniversalFamily.lean:152` | Lib | yes | 1409 | 2472 |
| 15 | `exists_occursInWeight` | `src/Lib/Shimura/Transfer/PELDataExistence.lean:118` | Lib | yes | 488 | 492 |
| 16 | `exists_pel` | `src/Lib/Shimura/Transfer/PELDataExistence.lean:235` | Lib | yes | 108 | 108 |
| 17 | `LineBundle.IsProjEmbedding.nonempty_uniformisation` | `src/Lib/Shimura/Uniformisation/UniformisationExists.lean:192` | Lib | no | 140 | 209 |
| 18 | `siegel_weil` | `src/Lib/SiegelWeil/Formula/SiegelWeilFormula.lean:15` | Lib | yes | 356 | 387 |
| 19 | `abs_log_mass_ratio_sub_le` | `src/Lib/SiegelWeil/Mass/MassRatio.lean:16` | Lib | yes | 178 | 193 |
| 20 | `isSharp_modDatum` | `src/Lib/SiegelWeil/RallisInner/SharpData.lean:448` | Lib | yes | 103 | 103 |
| 21 | `isEdge_of_isJointHarmonic` | `src/Lib/Weil/Lift/Edge.lean:113` | Lib | yes | 234 | 390 |
| 22 | `exists_data` | `src/New/Data/DataExist.lean:47` | New | yes | 173 | 263 |
| 23 | `Data.integral_forms_long` | `src/New/Endgame/LongForms.lean:60` | New | no | 8612 | 16797 |
| 24 | `Data.exists_family_covolumeSq_le` | `src/New/Endgame/LongForms.lean:75` | New | no | 1537 | 2630 |
| 25 | `entireL_ne_zero_of_primeError_le` | `src/New/Endgame/OneSidedCriterion.lean:23` | New | no | 227 | 317 |
| 26 | `exists_isEquivariantLift` | `src/New/Exchange/ExchangeDifference.lean:23` | New | no | 121 | 141 |
| 27 | `IsEquivariantLift.apply_stdColDatum_eq_zero` | `src/New/Exchange/StandardCoefficients.lean:14` | New | no | 333 | 386 |
| 28 | `Data.exists_isTriangle` | `src/New/Exchange/TriangleArrows.lean:110` | New | no | 371 | 1517 |
| 29 | `Data.exists_besselSystem` | `src/New/Filling/FillingData.lean:51` | New | no | 398 | 1644 |
| 30 | `Data.ramifiedColumns_fill_rows` | `src/New/Filling/FillingTheorem.lean:16` | New | no | 3045 | 9766 |
| 31 | `Filling.card_reducedImage_besselS` | `src/New/Filling/GlobalToLocal.lean:273` | New | no | 164 | 179 |
| 32 | `RealPlaceSizes.haarRatio_spec` | `src/New/RealPlace/ComplexGauge.lean:48` | New | no | 182 | 182 |
| 33 | `Gauge.lintegral_selfNorm_le` | `src/New/RealPlace/LocalTheorem.lean:117` | New | no | 130 | 230 |
| 34 | `Gauge.formMajorant_sq_le` | `src/New/RealPlace/LocalTheorem.lean:365` | New | no | 114 | 214 |
| 35 | `carrierForm_spec` | `src/New/Rows/NaturalFormNear.lean:18` | New | no | 219 | 1222 |
| 36 | `Data.seesaw` | `src/New/Seesaw/SeesawTheorem.lean:128` | New | no | 2004 | 2118 |

## Statements

### `Space.IsForm.norm_le_of_firstMinimum_lt`

`src/Lib/Adelic/CuspForms/CuspStep.lean:75` · src/Lib (background)

Deep in the cusp (first minimum of the moved lattice below (δ/(Mκ²))ⁿ, κ = `cuspConst`), a form of level K(M) whose type is a cusp kernel is bounded by its oscillation C over x with dist x 1 ≤ δ.

Cited by the repository: None in this docstring or this module doc. The works below come from the Source line of Lib.Adelic.CuspForms.Petersson, which this module doc points to with '(known result; see Lib.Adelic.CuspForms.Petersson)': A. Borel, Automorphic forms on reductive groups (Park City lectures), 7.6-7.9 and 8.3-8.4; via Lib.Adelic.CuspForms.Petersson: I. Satake, Caractérisation de l'espace des Spitzenformen, Sém. H. Cartan 10 (1957/58), exp. 9 bis; via Lib.Adelic.CuspForms.Petersson: R. Godement, Série de Poincaré et Spitzenformen, ibid., exp. 10; via Lib.Adelic.CuspForms.Petersson: R. Godement, The spectral decomposition of cusp forms, Proc. Sympos. Pure Math. 9 (1966) 225-234

`REFERENCES.md`: no entry: `Lib/Adelic/CuspForms/CuspStep` is not in the citation table and not in the list of files whose citations were not part of the check. The table rows for the pointed-to module `Lib/Adelic/CuspForms/Petersson` are: 'Borel, Automorphic forms on reductive groups (Park City)', work found, no place given; 'Godement, Série de Poincaré et Spitzenformen, exp. 10', place confirmed at second hand; 'Godement, The spectral decomposition of cusp forms, PSPM 9 (1966) 225-234', place confirmed at seco

```lean
/-- Let F be a form of level K(M), its type a cusp kernel, N ≠ 0 in the different, κ =
`cuspConst`, 0 < δ ≤ 1, λ(g) < (δ/(Mκ²))ⁿ. If |F(gx) − F(g)| ≤ C for real x with all ‖x_w −
1‖ ≤ δ, then |F(g)| ≤ C. -/
axiom _root_.Space.IsForm.norm_le_of_firstMinimum_lt (hF : V.IsForm e F) (he :
  IsCuspKernel B e) {N} [NeZero N] (hN' : ↑N ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0) (hK :
  HasLevel F (principalLevel n M)) {δ} (h0 : 0 < δ) (h1 : δ ≤ 1) {g C} (h :
  (V.move g).firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ card n)
  (c : ∀ x, dist x 1 ≤ δ → ‖F (g * (x, 1)) - F g‖ ≤ C) : ‖F g‖ ≤ C
```

### `Model.exists_galois_rep`

`src/Lib/Cohomology/PointClass/GaloisRep.lean:218` · src/Lib (background)

```lean
/-- For a model of neat level over a localisation of O_E where safe primes survive, σ : ℂ ≅
ℚ̄_ℓ, and J supported at σ|E, in weights where θ occurs, some continuous ρ : Gal(Ω/E) →
GL_N(ℚ̄_ℓ) satisfies `SphericalClause` at each safe w, with jumps including J and the
Hecke polynomial of σθ_w.

Known result: Galois representation cut out of cohomology by a Hecke eigensystem;
Eichler-Shimura. -/
axiom Model.exists_galois_rep {E} [Field E] [CMBase E] {a d₀} [HasQuadSubfield _ E] {𝔑 ν R}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ} [NeZero a] (hN : IsNeat (Fin a) 𝔑) [ThePrime ℓ] [Algebra E Ω] M
    (hM : ∀ w, IsSafe 𝔑 w → M ≤ w.1.primeCompl) [_root_.IsLocalization M R] [PadicIso ℓ] (θ :
  SafePlace 𝔑 → _) J (hJ : ∀ u ∈ J, 0 ≤ u ∧ OccursInWeight a ν θ u.toNat) : ∃ ρ : PadicRep _ ℓ,
  Continuous ρ.rep ∧ ∀ w, SphericalClause ρ.rep
  OccursIn (if algebraMap E ℂ = · then J else 0) w.1.1 (heckePoly w.1.1.q a (ιℓ <| θ w ·))
```

### `exists_kolyvagin_cocycles`

`src/Lib/Cyclotomic/Kolyvagin/ComponentBound.lean:57` · src/Lib (background)

```lean
/-- Kolyvagin derivatives. Let Υ* = cyc^{e+1}ψ, M = Nlⁿ, P a finite set of primes ≡ 1 mod cM, B
above a prime p ≡ 1 mod M∏P. There are Υ*-cocycles κ_S (S ⊆ P) in O/lⁿ, zero at γ and on
inertia over ℚ(μ_N) off l, p and S, such that: if κ_∅ kills inertia at B, then (Υ*(γ) − 1)∑
m_c(a/M)a^eψ(a) = 0 in O/lⁿ, summed over units a mod M (m_c = `floorDiff` c); and for q
in P∖S and a Frobenius φ at A above q, κ_S(φ) is a value of κ_{S∪{q}} on inertia at A.

Known result: Kolyvagin's derivative classes of the Euler system of Gauss sums. -/
axiom exists_kolyvagin_cocycles
    {O : Type} [CommRing O] {B : ClosurePlace} {N : ℕ} {l : ℕ} {n : ℕ} [NeZero N] [Fact (Nat.Prime l)] [Algebra ℤ_[l] O] {ψ : DirichletCharacter O N} (e : ℕ) (c : ℕ) (γ : Gal(Ω/ℚ)) {P : Finset Nat.Primes} (hP : ∀ q ∈ P, (↑q : ℕ) ≡ 1 [MOD c * (N * l ^ n)]) {p : Nat.Primes} (h2 : (↑p : ℕ) ≡ 1 [MOD N * l ^ n * ∏ q ∈ P, (↑q : ℕ)]) (h3 : (ValuationSubring.valuation B : Ω → ValuationSubring.ValueGroup B) (↑(↑p : ℕ) : Ω) < 1) : ∃ κ :
  _ → _ → QuotSpan (l ^ n : O), ((∀ τ ∈ inertiaGroup _ B, κ ∅ τ = 0) →
  (cycPowDirichlet l (e + 1) ψ γ - 1 : O) • ↑(∑ a : (ZMod (N * l ^ n))ˣ, floorDiff c (ofZMod _
  a.1) * (a.1.val ^ e * ψ a.1.val)) = (0 : QuotSpan (l ^ n : O))) ∧ ∀ S ⊆ P, κ S ∈ vanishingCocycles
  (cycPowDirichlet l (e + 1) ψ) _ (inertiaOff N l (insert p S)) ∧ κ S γ = 0 ∧ ∀ q ∈ P, q ∉ S → ∀ A
  φ, IsFrob A q φ → A.valuation (q : Ω) < 1 → ∃ τ ∈ inertiaGroup _ A, κ (insert q S) τ = κ S φ
```

### `integral_tail_le`

`src/Lib/DiscreteSeries/FlenstedJensen/TailBounds.lean:57` · src/Lib (background)

```lean
/-- For l=2λ of gap 500n³+B with all |l_a| ≤ L and a natural number c > 8n², the function
deg_λ·(2/‖g‖)^c is integrable on U(diag ε), with integral at most 8(2000(n+L+1)⁶)^{2n²}·2^c. -/
axiom integral_tail_le :
    ∀ {n : Type} [inst : Fintype n] {ε : n → ℤˣ} {l : HCParam ε} [Nonempty n] {B : ℕ} [hg : HCParam.HasLargeGap l B] {L : ℕ},   (∀ (a : n), |l a| ≤ (↑L : ℤ)) →     ∀ (c : ℕ),       8 * Fintype.card n ^ 2 < c →         have f : ↥(USign ε) → ℝ := fun (g : ↥(USign ε)) ↦ HCParam.formalDegree l * (2 / ‖(↑(↑g : GL n ℂ) : Matrix n n ℂ)‖) ^ c;         @MeasureTheory.Integrable _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace f MeasureTheory.MeasureSpace.volume ∧ (@MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace MeasureTheory.MeasureSpace.volume fun (g : ↥(USign ε)) ↦ f g) ≤ 8 * (2000 * (HAdd.hAdd (α := ℝ) (↑(Fintype.card n) : ℝ) (↑L : ℝ) + 1) ^ 6) ^ (2 * Fintype.card n ^ 2) * 2 ^ c
```

### `exists_near_max`

`src/Lib/DiscreteSeries/Holomorphic/NearMaximum.lean:22` · src/Lib (background)

```lean
/-- Let F ≠ 0 be rapidly decreasing, automorphic of level ς = −ς̄, Im Φ_wς ∈ (0,c], c ≥ 1,
holomorphic of weight in [−B,B], B ≥ 2, gap 1. Some z has F(z) ≠ 0, |F| ≤ 2|F(z)|, and
|F(g)| ≥ |F(z)| implies `Space.firstMinimum`(g) ≥ (Bc)^{−½}.

Known result: A cusp form is large only away from the cusps (Siegel's argument). -/
axiom exists_near_max {E n} [Field E] [CMType E] [Fintype n] {s : n → _} [Nonempty n] {V : Space E n
  s} {o u F} (B c) {ς : 𝓞 E} (ho : IsPosFirstOrder s o) (hu : ∀ w, HasHolGap s (u w) 1) (hu' :
  ∀ w i, |↑(u w i)| ≤ B) (h2 : 2 ≤ B) (c1 : 1 ≤ c) (hς : star ς = -ς) (hc : ∀ w, (Φ w ς.val).im ∈
  Set.Ioc 0 c) (hF : F ∈ rapidOfLevel V ς) (hH : IsAdelicHol o u F) (h0 : F ≠ 0) : ∃ z, F z ≠ 0 ∧
  (∀ x, ‖F x‖ ≤ 2 * ‖F z‖) ∧ ∀ g, ‖F z‖ ≤ ‖F g‖ → (√(B * c))⁻¹ ≤ (V.move g).firstMinimum
```

### `exists_branching_matrix`

`src/Lib/GLn/Branching/Branching.lean:224` · src/Lib (background)

Integer branching matrix from rank n+1 to n for Weyl modules: equivariant over fields of characteristic 0, with norm bound L^{3L} in Gram norms, and spanning the unitarily equivariant branching maps (src/Lib; docstring tag 'Known result: Branching from GL(n+1) to GL(n) with multiplicity one').

Cited by the repository: Goodman, Wallach 2009, Theorem 8.1.1 (module doc, branching paragraph); Zhelobenko, Compact Lie Groups and their Representations, 1973, ch. X (module doc, branching paragraph); Molev, Gelfand-Tsetlin bases for classical Lie algebras, arXiv math/0211289 (module doc, branching paragraph); Fulton, Harris, Representation Theory, 1991, section 15.5 (module doc, paragraph on the dual of a Weyl module and the Cartan component)

`REFERENCES.md`: REFERENCES.md rows naming `Lib/GLn/Branching/Branching`: 'Goodman, Wallach, Symmetry, Representations, and Invariants, 2009': compared, place confirmed. 'Fulton and Harris, Representation Theory (1991)' and 'Fulton, Harris, Representation Theory, 1991': compared, place confirmed. 'Grinberg, An Introduction to Algebraic Combinatorics': compared, place confirmed. 'Jantzen 2003, II.14.20': work found, no place given. 'Jantzen 2003, II.2.13' and 'Jantzen, Representations of Algebraic Groups, 2nd ed.

```lean
/-- Branching from rank n+1 to n = |n_τ|: let κ = γ+κ', κ₀(h) = κ'(h)+γ(h+1) for 0<h<n, e₀ =
e+κ'(n), κ'(i) = 0 for i<q. Some integer matrix br satisfies `SpansBranchingMaps`,
br·ρ_{κ,e}(diag(g,s)) = ∏_τ s_τ^{e_τ+∑_{1≤h≤n}γ_τ(h)}·ρ_{κ₀,e₀}(g)·br over fields of
characteristic 0, and ‖br‖ ≤ L^{3L} in Gram norms whenever L ≥ ∑_τ∑_{q≤h<n} hκ₀(h).

Known result: Branching from GL(n+1) to GL(n) with multiplicity one. -/
axiom exists_branching_matrix
    {Φ : Type} [Fintype Φ] {n : Φ → Type} {N : Φ → Type} [(τ : Φ) → Fintype (n τ)] [(τ : Φ) → Fintype (N τ)] (ι : (τ : Φ) → n τ ⊕ Unit ≃ N τ) {κ : Φ → ℕ → ℕ} {γ : Φ → ℕ → ℕ} {κ' : Φ → ℕ → ℕ} (κ₀ : Φ → ℕ → ℕ) (q : ℕ) (e e₀ : Φ → ℤ) (k : γ + κ' = κ) (h₀ : ∀ τ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1)) (hq : ∀ τ, ∀ i < q, κ' τ i = 0) (h₁ : ∀ τ, e₀ τ = e τ + κ' τ (rankAt n τ)) : ∃ br : Matrix (WeylIndexFam n κ₀) (WeylIndexFam N κ) ℤ,
  (∀ R [Field R] [CharZero R] g (s : Φ → Rˣ) x, (∀ τ, (x τ).1 = blockScalar ι
  (g · |>.1) (s · |>.1) τ) → br.map (@Int.cast R _) * weylRep κ e x = (∏ τ,
  s τ ^ (diagramWeight (rankAt N) γ (τ, 0) + e τ)) • (weylRep κ₀ e₀ g * br.map (@Int.cast R _))) ∧
  (∀ L, ∑ τ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L → ∀ ξ, weylNormSq (br.map (↑) *ᵥ ξ) ≤
  ((L ^ L) ^ 3) ^ 2 * weylNormSq ξ) ∧ SpansBranchingMaps ι e₀ e (br.map (↑))
```

### `exists_rep_span_diagonal`

`src/Lib/GaloisRep/Division/MultiplicityFreeSum.lean:182` · src/Lib (background)

```lean
/-- Suppose that for each τ some continuous ρ_τ is, along the filter F of places w, unramified
or crystalline, with J(τ) occurring among its jumps at τ and P_w killing geometric
Frobenius. Then one continuous r, whose image spans all diagonal matrices, does this for all
τ. -/
axiom exists_rep_span_diagonal {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [EmbeddedNumberField E]
  (F : Filter (FinPlace E)) J (P : FinPlace E → (PadicAlgCl ℓ)[X]) (h : ∀ τ, ∃ ρ : PadicRep Gal(Ω/E)
  ℓ, Continuous ρ.rep ∧ ∀ᶠ w in F, SphericalClause ρ.rep OccursIn (Set.indicator {τ} J) w (P w)) :
  ∃ b, ∃ r : GalRep ℓ E (Fin b), Continuous r ∧ (∀ v, diagonal v ∈ span (PadicAlgCl ℓ)
  (.range fun g ↦ (r g).1)) ∧ ∀ᶠ w in F, SphericalClause r OccursIn J w (P w)
```

### `exists_quadratic_step`

`src/Lib/GaloisRep/Main/AttachedDeterminant.lean:121` · src/Lib (background)

```lean
/-- For E stably unramified, n ≠ 0, some χ gives a step E' ⊃ ℚ(√−D), split above n. With N =
G_{E'} ∩ ker χ: G_E = NH if H contains inertia at all x ∤ n of small norm; at w ∣ n, G_w
fixes E', and χ kills I_w, and G_w if w is split. -/
axiom exists_quadratic_step :
    ∀ (E : Type) [inst : Field E] [inst_1 : EmbeddedNumberField E] [inst_2 : NumberField.IsCMField E] [StablyUnram E] (n : ℕ),   n ≠ 0 →     ∃ (χ : SubmoduleElem (M := Gal(Ω/E) → QZ) (QZChar Gal(Ω/E))),       let E' : IntermediateField E Ω := QZChar.stepField χ;       have U : Subgroup Gal(Ω/E) := QZChar.ker (QZChar.symmetrise χ);       have N : Subgroup Gal(Ω/E) := U ⊓ QZChar.ker χ;       ∃ (D : ℕ) (x : HasQuadSubfield D ↥E'), IsStep (↥E') (QZChar.ideleChar χ) ∧ (∃ (m : ℕ), ∀ (H : Subgroup Gal(Ω/E)), inertiaAbove {x : FinPlace E | (↑n : NumberField.RingOfIntegers E) ∉ IsDedekindDomain.HeightOneSpectrum.asIdeal x ∧ FinPlace.q x ≤ m} ⊆ (↑H : Set Gal(Ω/E)) → ∀ (g : Gal(Ω/E)), ∃ h ∈ H, g * h ∈ N) ∧ (∀ (u : FinPlace ↥E'), (↑n : NumberField.RingOfIntegers ↥E') ∈ IsDedekindDomain.HeightOneSpectrum.asIdeal u → IsSplitPrimeToDisc (d := D) (FinPlace.below (↥(QuadField D)) u)) ∧ ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w → (↑n : NumberField.RingOfIntegers E) ∈ IsDedekindDomain.HeightOneSpectrum.asIdeal w → decompGroup Gal(Ω/E) A ≤ U ∧ inertiaGroup Gal(Ω/E) A ≤ N ∧ (FinPlace.IsSplit w → decompGroup Gal(Ω/E) A ≤ N)
```

### `sphericalCompat_of_odd`

`src/Lib/GaloisRep/Main/AvatarCompatibility.lean:104` · src/Lib (background) · named in the request

```lean
/-- Odd rank, by descent along one quadratic step (no patching). The representation
of step `0` is conjugate to that of each later step where both are defined; it is extended by `1`
on the elements `K` that all later steps kill, and inertia groups lie in `K`.

Known result: Galois representations attached to forms on definite unitary groups. -/
axiom sphericalCompat_of_odd {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [EmbeddedNumberField E]
  [CMType E]
  [StablyUnram E] {a} (ha : Odd a) w : SphericalCompat E (Fin a) a w
```

### `finite_padic_cohomology`

`src/Lib/PadicComparison/CrystallineFrobenius/CrystallineCohomology.lean:46` · src/Lib (background)

Hⁿ(Y_Ω, ℤ_p), computed on test rings, is a finitely generated ℤ_p-module for Y proper over R and charted over Ω (src/Lib; docstring tag 'Known result: Finiteness and Galois continuity of p-adic étale cohomology').

Cited by the repository: SGA 4, Exp. XIV (Artin), finiteness for proper morphisms (module doc, finiteness paragraph); Scholze 2013 Thm 1.1 (module doc, finiteness paragraph); by duality, Zavyalov arXiv 2301.03821 Appl. 1.3.4 (module doc, finiteness paragraph); P. Scholze, p-adic Hodge theory for rigid-analytic varieties, Forum Math. Pi 1 (2013), Thm 1.3 and 5.1 (module doc, primitive comparison paragraph)

`REFERENCES.md`: Not part of the check. `Lib/PadicComparison/CrystallineFrobenius/CrystallineCohomology`* is listed under 'Files whose citations were not part of the check', and the star marks 'a file that gives places'. No citation row names this file. 'Scholze, p-adic Hodge theory for rigid-analytic varieties' has a row (work found, no place given), but only for other files. ATTRIBUTION.md has no entry for this file.

```lean
/-- Let Ω, the algebraic closure of ℚ, be an R-algebra, and Y proper over R and charted over Ω
(`IsCharted`). Then Hⁿ(Y_Ω, ℤ_p), computed on test rings, is a finitely generated
ℤ_p-module for every n.

Known result: Finiteness and Galois continuity of p-adic étale cohomology. -/
axiom finite_padic_cohomology
    {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra (↑R : Type) Ω] {Y : CategoryTheory.Over (AlgebraicGeometry.Spec R)} [IsCharted Y Ω] [AlgebraicGeometry.IsProper Y.hom] (n : ℕ) : Module.Finite ℤ_[p] (H (freeAb (testIncl ⋙ geomPoints R Ω Y))
  ellAdicCoeff n)
```

### `avatarCompatAt_of_type_eq_zero`

`src/Lib/PadicHodge/Characters/LocalCharacters.lean:60` · src/Lib (background)

```lean
/-- Local-global compatibility `AvatarCompatAt` holds at A over w for the ℓ-adic avatar of an
algebraic Hecke character θ of a totally complex E whose exponent n_σ vanishes for every σ
with ισ inducing w. -/
axiom avatarCompatAt_of_type_eq_zero (hk : ∀ σ, inducedPrime σ = w → θ.1.2.toAdd σ = 0) :
  AvatarCompatAt w θ
```

### `IsAppellHumbert.finrank_sq_eq_relIndex`

`src/Lib/Shimura/ComplexTheta/ThetaDimension.lean:143` · src/Lib (background)

Frobenius' dimension formula for theta functions (Known result): for Appell–Humbert data with positive Riemann form, dim(theta space)² = [dual lattice : L], the dimension is positive, and the twisted translations by the dual lattice span End(theta space).

Cited by the repository: G. Frobenius, Über die Grundlagen der Theorie der Jacobischen Functionen, Crelle 97 (1884); Birkenhake–Lange, Complex Abelian Varieties, 3.2.7, 4.1.5, 6.4; D. Bump, A. Pekker, Proc. AMS 130 (2002) 3473–3481 (survey of proofs)

`REFERENCES.md`: Listed only under 'Files whose citations were not part of the check', as `Lib/Shimura/ComplexTheta/ThetaDimension`, without the star that marks a file that gives places. It has no row in the citation table, and Frobenius, Birkenhake–Lange and Bump–Pekker have no rows. ATTRIBUTION.md has no entry.

```lean
/-- For Appell–Humbert data with positive Riemann form, the twisted translations by the dual
lattice span the endomorphisms of the space of theta functions, whose dimension is positive
and has square the index of L in the dual lattice.

Known result: Frobenius' dimension formula and irreducibility of the theta group. -/
axiom IsAppellHumbert.finrank_sq_eq_relIndex
    {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} [IsFullRankLattice L] {B : LatticeForm L} {χ : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] : span ℂ (Set.range hB.thetaShiftEnd) = ⊤ ∧
  finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup ∧ 0 <
  finrank ℂ (B.thetaSpace χ)
```

### `exists_model`

`src/Lib/Shimura/IntegralModel/ModelExistence.lean:21` · src/Lib (background)

```lean
/-- Given a universal family for D over R (`UniversalFamily`), if the level 𝔑 is neat, β = (1 +
√−d₀)/2 and every safe place is good for D, then for any positive finite number of marked
points there is a model of level 𝔑 over R (`Model`).

Known result: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation. -/
axiom exists_model {E} [Field E] [CMBase E] {d₀} [HasQuadSubfield _ E]
  {R} {D : PEL E} (U : UniversalFamily D R) (hN : IsNeat D.Index D.𝔑) (hβ : D.β =
  algebraMap _ _ (QuadField.c₀ d₀))
  (hG : ∀ w, IsSafe D.𝔑 w → D.IsGoodAt w.1) ν [NeZero ν] : Nonempty (Model D.Index d₀ D.𝔑 ν R)
```

### `nonempty_universalFamily`

`src/Lib/Shimura/ThetaModuli/UniversalFamily.lean:152` · src/Lib (background)

```lean
/-- Let D be PEL data and R ⊂ E a localisation of O_E whose maximal ideals lie over primes good
for D (`PEL.IsGoodAt`). Then a universal theta family `UniversalFamily` exists: its base is
projective and smooth over R, with dense, holomorphically modelled complex objects.

Known result: Moduli of abelian varieties by theta values (theta-null embedding, universal
family). -/
axiom nonempty_universalFamily
    {E : Type} [Field E] [CMBase E] {D : PEL E} {M : Submonoid (NumberField.RingOfIntegers E)} {R : Subalgebra (NumberField.RingOfIntegers E) E} [IsLocalization M R] (hM : M ≤ nonZeroDivisors (𝓞 E)) (hR : ∀ (m : Ideal ↥R), m.IsMaximal → D.IsGoodAt (Ideal.comap (Algebra.algebraMap (NumberField.RingOfIntegers E) ↥R) m)) : Nonempty (UniversalFamily D R)
```

### `exists_occursInWeight`

`src/Lib/Shimura/Transfer/PELDataExistence.lean:118` · src/Lib (background)

```lean
/-- For a odd and E⁺ ≠ ℚ, the weight κ extends to ξ on GL_a(E), with x̄ ∈ ℚ(√−d₀)^× acting by
s₀(x)^{−μ} s̄₀(x)^{−A}. For σ over s₀, a CM type with Φ(v₀) = σ alone over s₀ and neat
level, eigenvalues of test vectors in `definiteForms` occur in weights z + μ ≥ 0, z the
jumps of κ at σ.

Known result: Transfer of eigensystems between inner forms of a unitary group differing at a real
place. -/
axiom exists_occursInWeight {E} [Field E] [CMType E] {a d₀} [HasQuadSubfield d₀ E] (ha : Odd a) (i :
  QuadField d₀ →+* E) s₀ (κ : Weight E) : ∃ (ξ : Representation ℂ (GL (Fin a) E) _) (μ N : ℕ) (A : _
  → ℤ), A s₀ = μ ∧ (∀ y, (stdSpace E _).weightRep κ.1 κ.2 (entryConj y) = ξ y.1) ∧ (∀ x : (QuadField
  d₀)ˣ, ξ (.scalar _ (star (x.map i))) = (∏ s, s x ^ (-A s)) • 1) ∧ ∀ σ, σ.comp i = s₀ → ∀ z ∈ jumps
  κ a σ, 0 ≤ z + μ ∧ ∀ [Ψ : CMBase E] {𝔑 w₀ w₁ J χ φ} {θ : SafePlace 𝔑 → ℕ → ℂ}, Ψ.Φ v₀ = σ →
  (∀ v ≠ v₀, (Ψ.Φ v).comp i ≠ (Ψ.Φ v₀).comp i) → IsNeat (Fin a) 𝔑 → IsTestVector 𝔑 (rightRegular ..)
  φ w₀ w₁ (J := J) χ → φ ∈ definiteForms 𝔑 ξ → (∀ w j, (rightRegular ..).asAlgebraHom (heckeSum _ ℂ
  w.1 j) φ = θ w j • φ) → OccursInWeight a N.succ θ (z + μ).toNat
```

### `exists_pel`

`src/Lib/Shimura/Transfer/PELDataExistence.lean:235` · src/Lib (background)

```lean
/-- For E ⊇ ℚ(√−d) stably unramified, σ: E → ℂ, finitely many places B: some CM type with Φ_{v₀}
= σ, other Φ_v ≠ σ on ℚ(√−d), and N prime to B give at each level 0 ≠ 𝔑 ∈ (N) PEL data with
signs, β = (1 + √−d)/2, good at safe places.

Known result: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation. -/
axiom exists_pel n {d E} [Field E] [NumberField E] [IsCMField E] [HasQuadSubfield d E] [NeZero n] [StablyUnram E]
    σ (B : Finset (FinPlace E)) : ∃ Ψ : CMBase E, (Ψ.Φ v₀ = σ ∧ ∀ v ≠ v₀, (Φ v).comp (algebraMap (QuadField d)
    E) ≠ (Ψ.Φ v₀).comp (algebraMap ..)) ∧ ∃ N : ℕ+, (∀ w ∈ B, ↑N ∉ w.1) ∧ ∀ 𝔑 ≠ 0, ↑N ∣ 𝔑 → ∃ D :
    PEL E, D.rank = n ∧ D.𝔑 = 𝔑 ∧ D.β = algebraMap _ _ (c₀ d) ∧ ∀ w, IsSafe 𝔑 w → D.IsGoodAt w.1
```

### `LineBundle.IsProjEmbedding.nonempty_uniformisation`

`src/Lib/Shimura/Uniformisation/UniformisationExists.lean:192` · src/Lib (background)

```lean
/-- Uniformisation: an abelian variety A over ℂ, smooth of relative dimension d and embedded in
projective space by a linear system N, admits a uniformisation ℂ^d/L ≅ A(ℂ). -/
axiom LineBundle.IsProjEmbedding.nonempty_uniformisation
    {A : CategoryTheory.Over (AlgebraicGeometry.Spec ↧ℂ)} {ι : Type} {d : ℕ} [Finite ι] {N : LineBundle A.left ι} [IsAbelianScheme A] (hN : N.IsProjEmbedding A.hom) (hd : SmoothOfRelativeDimension d A.hom) : Nonempty (Uniformisation A (Fin d → ℂ))
```

### `siegel_weil`

`src/Lib/SiegelWeil/Formula/SiegelWeilFormula.lean:15` · src/Lib (background)

```lean
/-- Siegel–Weil formula: for S split of rank 2p and rk T > 2p, the norms of the zero terms ev_L
are summable over the Lagrangians L of S, and for every f, h ↦ θ(ω(1,h)f) is integrable on
[U(T)] with mean ∑_L ev_L f.

Known result: Siegel–Weil formula in the convergent range. -/
axiom siegel_weil {E n m p} [Field E] [CMType E]
    [WeilData E] [Fintype n] [Fintype m] [Fintype p] {s t} {S : Space E n s} (T : Space E m t) (P :
  CompleteSplitting S p) (hm : 2 * card p < card m) : Summable (‖Lagrangian.zeroTerm (S :=
  S) T ·‖) ∧ ∀ f, Integrable (θ _ <| splitWeil S T ⟨1, ·⟩ f) T.quotMeasure ∧ ∫ h, θ _ (splitWeil S T
  (1, h) f) ∂T.quotMeasure = T.quotMeasure.real univ * tsum (Lagrangian.zeroTerm T · f)
```

### `abs_log_mass_ratio_sub_le`

`src/Lib/SiegelWeil/Mass/MassRatio.lean:16` · src/Lib (background)

Ratio of consecutive masses of unimodular hermitian lattices: log(mass_{j+1}/mass_j) is within 2/2^u of f·log(rd^{j+1/2} j!/(2π)^{j+1}) when 8f ≤ 2^u and j ≥ 4u + 12.

Cited by the repository: W. T. Gan, J. Hanke, J.-K. Yu, On an exact mass formula of Shimura, Duke Math. J. 107 (2001); M. Kirschmer, Definite quadratic and hermitian forms with small class number (2016), 4.2.7, 4.2.9

`REFERENCES.md`: not part of the check: `Lib/SiegelWeil/Mass/MassRatio` is listed, without a star, under 'Files whose citations were not part of the check'. There are no rows for Gan–Hanke–Yu or Kirschmer. ATTRIBUTION.md: no entry for this file.

```lean
/-- For a CM field E with Weil data, f infinite places and root discriminant rd: if 8f ≤ 2^u and
j ≥ 4u + 12, then log(mass_{j+1} / mass_j) differs from f·log(rd^{j+1/2} j! / (2π)^{j+1}) by
at most 2/2^u.

Known result: Mass formula for unimodular hermitian lattices: ratio of consecutive masses. -/
axiom abs_log_mass_ratio_sub_le E [Field.{0} E] [CMType E] [WeilData E] j u (hu : 8 * numInfPlaces
  E ≤ 2 ^ u) (hj : 4 * u + 12 ≤ j) : |log (mass E (j + 1)) - log (mass E j) - numInfPlaces E *
  ((j + 1 / 2) * log (rootDiscr E) + log j.factorial - (j + 1) * log (2 * π))| ≤ 2 / 2 ^ u
```

### `isSharp_modDatum`

`src/Lib/SiegelWeil/RallisInner/SharpData.lean:448` · src/Lib (background)

```lean
/-- Suppose the signs of S agree or 𝔪 ≠ (1), b has trivial tame part off 𝔪, and F ≠ 0 on
matrices mod 𝔪 has Ly = 1 on its support, L fixed. Then F ⊗ vac is sharp for principal level
𝔪, at the places dividing 𝔪𝔪̄. -/
axiom isSharp_modDatum b (hn : (∀ i j, s i = s j) ∨ Nonempty 𝔪.places) (L : Matrix n m 𝔪.ResRing)
  {F : Matrix m n _ → ℂ} (u : ∀ y, F y ≠ 0 → L * y = 1) {γ ψ} [hb : AutChar.HasWeight b γ ψ] (hψ :
  ∀ w ∉ 𝔪.places, ψ w = 1) (ne : star F ⬝ᵥ F ≠ 0) : IsSharp b 𝔪.places.conjClosure
  ((S.hom T).name 𝔪.places (𝔪.liftFn (F ∘ vecToMat)) (Space.vacElem _)) (𝔪.levelOfSubgroup ⊥)
  (star F ⬝ᵥ F / Fintype.card (m × n → 𝔪.ResRing) / Fintype.card (GL n 𝔪.ResRing))
```

### `isEdge_of_isJointHarmonic`

`src/Lib/Weil/Lift/Edge.lean:113` · src/Lib (background) · named in the request

Joint harmonics give edges between discrete series types: in positive ranks, the product over infinite places of joint harmonics with parameters l'_w, −l_w is an IsEdge for realPairWeil γ γ' with kernels typeKernel of l, l'.

Cited by the repository: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke Math. J. 61 (1990); Howe, JAMS 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8

`REFERENCES.md`: work found, no place given, and also listed as not part of the check: the row 'J.-S. Li, Theta lifting for unitary representations with nonzero cohomology | work found, no place given' lists Lib/DiscreteSeries/Theta/LocalThetaCorrespondence and Lib/Weil/Lift/Edge, and Lib/Weil/Lift/Edge* also appears in 'Files whose citations were not part of the check' (star: the file gives places). The row 'Howe, Transcending classical invariant theory, JAMS 2 (1989) | work found, no place given' lists only Li

```lean
/-- In positive ranks, if each Φ_w is a joint harmonic (`IsJointHarmonic`) with parameters l'_w,
−l_w for `FockDualPair.std` t s γ_w (−γ'_w), the Fock vector of ∏_w Φ_w (separate variables per
place) is a `IsEdge` for `realPairWeil` γ γ' with kernels `typeKernel` of l, l'.

Known result: Joint harmonics and global theta lifts between discrete series types. -/
axiom isEdge_of_isJointHarmonic
    {E : Type} {n : Type} {n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ} {γ : NumberField.InfinitePlace E → ℤ} {γ' : NumberField.InfinitePlace E → ℤ} {l : NumberField.InfinitePlace E → n → ℤ} {l' : NumberField.InfinitePlace E → n' → ℤ} {Φ : NumberField.InfinitePlace E → MvPolynomial (n' × n) ℂ} [Nonempty n] [Nonempty n'] (hΦ : ∀ w, IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w) (Φ w)) : IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t) ↑(∏ w, rename (w, ·) (Φ w))
```

### `exists_data`

`src/New/Data/DataExist.lean:47` · src/New (step of the argument)

Admissible data `Data P` exist at every large x, with log x₁ = x^{ε/6} ≥ (10⁶ log x)², log log b = ε log x and at least towerDeg s / log b thick places. It is src/New set-up, and New/Main.lean lists it as 'data at every large `x`'. The declaration's own docstring has no 'Known result' tag; the module's 'Known result' paragraph is about Behrend's construction, which the module doc calls an input.

Cited by the repository: Shapira, Behrend-type constructions for sets of linear equations, Acta Arith. 2006, Thm 1 (module doc, for Behrend's construction; the exists_data docstring cites nothing); Behrend, PNAS 32, 1946 (module doc: 'after Behrend')

`REFERENCES.md`: REFERENCES.md rows naming `New/Data/DataExist`: 'Behrend, PNAS 32, 1946': work found, no place given. 'Shapira, Behrend-type constructions for sets of linear equations, Acta Arith. 2006': work found, no place given. ATTRIBUTION.md has no entry for this file.

```lean
/-- Let 0 < ε < 1/100. For all large x there are admissible data with scale x, log x₁ = x^{ε/6}
≥ (10⁶ log x)², log log b = ε log x, and at least 3^c 2^s / log b thick places. -/
axiom exists_data P {ε : ℝ} (e0 : 0 < ε / 6) (e1 : ε < 1 / 100) : ∀ᶠ x in atTop, ∃ D : Data P,
    D.x = x ∧ log D.x₁ = x ^ (ε / 6) ∧ (1e6 * log x) ^ 2 ≤ log D.x₁ ∧
    log (log D.b) = ε * log x ∧ towerDeg D.s / log D.b ≤ #D.thick
```

### `Data.integral_forms_long`

`src/New/Endgame/LongForms.lean:60` · src/New (step of the argument) · named in the request

Theorem C (integral forms are long): n ≥ (1 − 4/b²)·rowDim independent rows of index ≤ δ whose untwisted lifts have squared covolume ≤ e^V at every σ satisfy rowDim·(h_main − 3·fa log⁴ b) ≤ V + 2δ.

`REFERENCES.md`: no entry: `New/Endgame/LongForms` is in neither the table nor the list of files not part of the check; ATTRIBUTION.md has no entry. GUIDE.md names it as main theorem C: 'C, integral forms are long (`Data.integral_forms_long`, in Endgame/LongForms)'; the header comment of src/New/Main.lean lists `integral_forms_long` as 'the entries above together (Theorem C)'.

```lean
/-- Integral forms are long: if n ≥ (1 − 4/b²)D independent rows, D = dim(rows), have index at
most δ and their untwisted lifts have squared covolume ≤ e^V at all σ ∈ Aut ℂ, then D(h_main
− 3fa log⁴ b) ≤ V + 2δ. -/
axiom Data.integral_forms_long
    {P : Parameters} {D : Data P} {n : ℕ} {y : Fin n → SubmoduleElem D.rows} {δ : ℝ} {V : ℝ} (i : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * (↑D.rowDim : ℝ) ≤ (↑n : ℝ)) (I : D.IndexLe y δ) (hV : ∀ (σ : ℂ ≃+* ℂ), LevelPlaces.LevelForm.covolumeSq ((⇑(D.Θ 1) : ↥D.rows → (D.levelPlaces (Data.MFoldTwist.toTwist 1).toTameChar).LevelForm (Data.lastResLevel (Data.MFoldTwist.toTwist 1).toTameChar) (Data.lastLevelChar (Data.MFoldTwist.toTwist 1).toTameChar) D.columnsY (D.lastEntry D.m)) ∘ y) σ ≤ Real.exp V) : D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
  V + 2 * δ
```

### `Data.exists_family_covolumeSq_le`

`src/New/Endgame/LongForms.lean:75` · src/New (step of the argument) · named in the request

Step of the argument (New; module is 'Part of' the inequality (⋆)): Theorems A and B (`short_forms`, `enough_forms`) give n ≥ (1 − 4/b²)·rowDim independent rows of index ≤ 5·rowDim·log(1+b²)·budget whose untwisted lifts have squared covolume ≤ exp(n(h_main − m·remainder + logB·budget)). New/Main lists it as 'A and B together'.

`REFERENCES.md`: no entry: `New/Endgame/LongForms` is in neither the REFERENCES.md table nor its list of unchecked files. ATTRIBUTION.md: no entry. The module doc cites no work.

```lean
/-- There are n ≥ (1 − 4/b²)D independent rows, D = dim(rows), of index at most 5D log(1 + b²)
fa log³ b, whose untwisted lifts have squared covolume at most exp(n(h_main − m·rem + fa
log⁴ b)) at all σ ∈ Aut ℂ. -/
axiom Data.exists_family_covolumeSq_le (D : Data P) : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
  (∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, D.IndexLe y δ) ∧ ∀ σ,
  covolumeSq (D.Θ 1 ∘ y) σ ≤ exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget))
```

### `entireL_ne_zero_of_primeError_le`

`src/New/Endgame/OneSidedCriterion.lean:23` · src/New (step of the argument)

One-sided criterion (a step of the argument; New/Main.lean calls it 'Landau's lemma'): if β > 1/2 and primeError d M x ≤ x^(β−1) eventually for every prime d in a unit class a mod M (all such d ≡ 7 mod 8 and prime to M), then entireL χ has no zero with Re s > β, for every χ mod M.

Cited by the repository: Related work: M. Suzuki, On variants of Chebyshev's conjecture, arXiv 2411.07436, 2024; Related work: Montgomery–Vaughan, Multiplicative Number Theory I, §15.1–15.2, 2007; Related work: Landau, Über einen Satz von Tschebyschef, 1905

`REFERENCES.md`: Module is in the checked table. Montgomery–Vaughan, Multiplicative Number Theory I has four rows under different spellings (e.g. 'H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I. Classical theory (2007)'), all 'compared, place confirmed'. 'Pintz, On the sign changes of π(x) − li(x), 1976–78' and 'Kaczorowski, On sign-changes in the remainder-term of the prime-number formula, 1984' are 'not compared, no place given'; these two are the related work of the module doc's other para

```lean
/-- One-sided criterion: let β > 1/2 and a be a unit mod M such that every prime d ≡ a is ≡ 7 mod 8,
prime to M, with R_M(x) ≤ x^{β−1} for large x (`primeError`). Then `entireL` χ has no zero in Re
s > β for any χ mod M.

One-sided bound for non-split primes gives a zero-free half-plane. -/
axiom entireL_ne_zero_of_primeError_le {M} [NeZero M] {a : ZMod M} {β} (hβ : 1 / 2 < β)
  (ha : IsUnit a) (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M.Coprime d) ∧ ∀ᶠ x in atTop, primeError
  d M x ≤ x ^ (β - 1)) ρ (hρ : β < ρ.re) (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0
```

### `exists_isEquivariantLift`

`src/New/Exchange/ExchangeDifference.lean:23` · src/New (step of the argument)

```lean
/-- For W of even rank, rapid v, v′ and c ∈ ℂ, there are a space M of data and a linear 𝒟
satisfying `IsEquivariantLift` such that for integral partners Φ, Ψ with Ψ locally constant, Ψ
∈ M and 𝒟Ψ = `thetaLarge` Φ − c·`thetaSmall` Ψ. -/
axiom exists_isEquivariantLift σ (hn : 2 ∣ card n) {v v'} (hv : IsRapidDatum v) (hv' :
  IsRapidDatum v') (c : ℂ) : ∃ M 𝒟, IsEquivariantLift
  𝔠 W (localChar _ (υ ^ card b) (card b))⁻¹ M 𝒟 ∧ ∀ {Φ Ψ}, IsLocallyConstant Ψ →
  IsPartner O σ 𝔠.χ Φ Ψ → Ψ ∈ M ∧ 𝒟 Ψ = thetaLarge W V 𝔠 v Φ - c • thetaSmall W V' 𝔠 v' Ψ
```

### `IsEquivariantLift.apply_stdColDatum_eq_zero`

`src/New/Exchange/StandardCoefficients.lean:14` · src/New (step of the argument)

```lean
/-- Assume `IsEquivariantLift` for M, 𝒟, nested adapted splittings, the standard Ψ of the frame in
M, and that ȷT-coefficients of 𝒟Ψ vanish on the parabolic for T = J_{V′} at unimodular
lattices and for invertible T off the real class of V′. Then 𝒟 kills every standard datum of
an integral z. -/
axiom IsEquivariantLift.apply_stdColDatum_eq_zero {E} [Field E] [CMType E] [H : WeilData E] {n a b
  m} [Fintype n] [Fintype a] [Fintype b] [Fintype m] {s t r μ} {𝔠 : SplitTameChar E μ} {ρ} {X :
  Space E m r} {W₁ : Space E n s} {W : Space E a t} {M 𝒟} (h : IsEquivariantLift 𝔠 X ρ M 𝒟) (D :
  X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D] [IsBaseAdapted D₁] {t'} (V' : Space
  E b t') (h₀ : ∀ T c z q g, (∃ Y, ∃ k ∈ intGL b (Ô E), scaleIdele E • V'.x * Y = q ∧ Y.map (.snd
  ..) * k ∈ U 1 ∧ V'.J = T) ∨ IsUnit T ∧ ¬RepresentedBy t' (T.map toAdele) → D.centreCoeff (H.j • T)
  (𝒟 (stdColDatum 𝔠.χ (adaptedFrame 𝔠.readsAt D).L')) (D.radicalElt c z * D.levi (q, g)) = 0) (hΨ :
  stdColDatum 𝔠.χ (adaptedFrame 𝔠.readsAt D).L' ∈ M) (σ : b ⊕ b ⊕ n ≃ m) {z} (i : IsIntMatrix O z) :
  𝒟 (stdColDatum 𝔠.χ z) = 0
```

### `Data.exists_isTriangle`

`src/New/Exchange/TriangleArrows.lean:110` · src/New (step of the argument)

Set-up step: for some descents, the lifts Data.triLift, orders Data.triangleOrder, cost Data.CostsSquares and embeddings of Data.triBase form an IsTriangle of size m (cost bound and second law for z false only).

Cited by the repository: [module doc, 'Related work'] Gan–Qiu–Takeda, Regularized Siegel–Weil formula and Rallis inner product formula (Thm 1.3), 2014; [module doc, 'Related work'] Bruinier–Funke, Injectivity of the Kudla–Millson lift, 2010; [module doc, 'Related work'] He, Compositions of theta correspondences, 2005

`REFERENCES.md`: not part of the check: New/Exchange/TriangleArrows* is in 'Files whose citations were not part of the check' (star: the file gives places), and no table row lists it. The row 'Gan–Qiu–Takeda, The regularized Siegel–Weil formula (second term identity), 2014 | work found, no place given' lists only New/Rows/Carrier and New/Rows/StackedDeterminants. Bruinier–Funke and He have no row. ATTRIBUTION.md: no entry for this file.

```lean
/-- For some descents d, the lifts `Data.triLift`, the orders `Data.triangleOrder`, the cost
`Data.CostsSquares` and the embeddings of `Data.triBase` in the forms at (i, 0) form a triangle
`IsTriangle` of size m; the cost bound and second law are asserted for z false only. -/
axiom exists_isTriangle : ∃ d, IsTriangle D.m (D.triangleOrder z) D.CostsSquares (D.triLift z) d
    (fun i ↦ (D.triNegEquiv z i).toLinearIsometry.comp (D.triBase z).subtypeₗᵢ) (z = false)
```

### `Data.exists_besselSystem`

`src/New/Filling/FillingData.lean:51` · src/New (step of the argument) · named in the request

At each infinite place, a Bessel system exists with the degree, U(κ)-type and dsKernel-reproducing property of the doubled parameter Data.paramW v (Filling.IsBessel).

Cited by the repository: Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; Related work: NIST DLMF §10.22; Related work: Baruch, Bessel distributions on the open cell, 2001–2004; Related work: Comtat et al., Effective Kuznetsov trace formula for GSp(4), 2025

`REFERENCES.md`: Not part of the check. New/Filling/FillingData is listed under "Files whose citations were not part of the check" with a star (a file that gives places). None of its related-work citations (Petersson 1932, NIST DLMF §10.22, Baruch, Comtat et al.) has a row in the citation table. ATTRIBUTION.md: no entry. Neither the docstring nor the module doc contains "known result" in any case.

```lean
/-- For every infinite place v there is a Bessel system on G₁ with the formal degree and the
reproducing property of the parameter ς(v) (doubled: `Data.paramW` v) and the U(X₀)-type with column
numbers `Data.κ` v, in the sense of `Filling.IsBessel`.

Real-place Bessel integrals: band limits, energy and open-cell bound. -/
axiom Data.exists_besselSystem v : ∃ B : BesselSystem _ D.b D.f,
  IsBessel B (D.paramW v) (D.κ v)
```

### `Data.ramifiedColumns_fill_rows`

`src/New/Filling/FillingTheorem.lean:16` · src/New (step of the argument) · named in the request

Filling theorem: for each subspace F of rows, some level translate of the projected Poincaré series of ramified columns pulls F back to dimension ≤ ((1 + φ)/2 + b⁻²)·dim Col (src/New). Neither the docstring nor the module doc says 'Known result'; the module doc says spanning by Poincaré series and the tight-frame link 'are known' and lists related work.

Cited by the repository: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932 (module doc, 'Related work'); Benedetto–Fickus, Finite normalized tight frames, 2003 (module doc, 'Related work'); Muić, Compactly supported Poincaré series and existence of cusp forms, 2010 (module doc, 'Related work')

`REFERENCES.md`: Not part of the check. `New/Filling/FillingTheorem` is listed without a star (so not marked as giving places) under 'Files whose citations were not part of the check'. No citation row names this file, and none names Petersson 1932, Benedetto–Fickus or Muić 2010. ATTRIBUTION.md has no entry for this file.

```lean
/-- Filling theorem: for c ≠ 0 and each space F of rows, with φ = dim F / dim(rows), some s in the
finite level group 𝖦 = `Data.G` (e₀ = `Data.e₀` projects to rows) has dim
(|𝖦|e₀s𝒫cE)⁻¹F ≤ ((1 + φ)/2 + b⁻²) dim Col. Here 𝒫 is the Poincaré series and E = `Data.ramifyingOp`
univ maps columns onto ramified columns.

Translates of the columns fill the rows. -/
axiom Data.ramifiedColumns_fill_rows :
  IsSpread (D.goodProjTranslate · ∘ₗ D.poincare ∘ₗ (c.1 • D.ramifyingOp .univ)) (D.b ^ 2)⁻¹
```

### `Filling.card_reducedImage_besselS`

`src/New/Filling/GlobalToLocal.lean:273` · src/New (step of the argument)

New, set-up (module tagged 'Set-up for this proof' and 'Part of: Phase sums are sharply dominated by local Bessel kernels'): the reduction image of the Bessel subgroup 𝖲 has order |image of 𝖧|·unipOrder.

`REFERENCES.md`: no entry: `New/Filling/GlobalToLocal` is in neither the REFERENCES.md table nor its list of unchecked files. ATTRIBUTION.md: no entry. The module doc cites no work.

```lean
/-- The image of the Bessel subgroup in the finite level group has order |image of
H|·`unipOrder`. -/
axiom card_reducedImage_besselS
    {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [WeilData E] : .card (S.reducedImage besselS) =
  .card (S.reducedImage besselH) * S.unipOrder
```

### `RealPlaceSizes.haarRatio_spec`

`src/New/RealPlace/ComplexGauge.lean:48` · src/New (step of the argument)

At the complex place the tower measure 𝖬 of the level is λ times Haar with 0 < λ < ∞; integrals of left-𝖴-invariant f ≥ 0 against θ_n ∗ ⋯ ∗ θ₀ equal λ times the integral over 𝖴\G₁, and λ·vol U(k)/vol U(r) ≤ 1.

Cited by the repository: [not cited in this file; listed as 'Related work' in New.RealPlace.LocalTheorem, which the module doc points to] Jacquet, Smooth transfer of Kloosterman integrals, 2003; [via New.RealPlace.LocalTheorem, 'Related work'] Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023; [via New.RealPlace.LocalTheorem, 'Related work'] Miao, Bessel functions and Kloosterman integrals on GL(n), 2024

`REFERENCES.md`: no entry: New/RealPlace/ComplexGauge appears nowhere in REFERENCES.md. The module its doc points to, New/RealPlace/LocalTheorem, is in 'Files whose citations were not part of the check' (no star). ATTRIBUTION.md: no entry for this file.

```lean
/-- For the level at ℂ, λ = `RealPlaceSizes.haarRatio` has 0 < λ < ∞, 𝖬 = λ·dy, ∫ f d(θ_n ∗ ⋯ ∗ θ₀)
= λ∫_{𝖴\G₁} f for measurable left 𝖴-invariant f ≥ 0, and λ·vol U(k)/vol U(r) ≤ 1, k = |κ|. -/
axiom RealPlaceSizes.haarRatio_spec : (hF.haarRatio ≠ 0 ∧ hF.haarRatio ≠ ∞) ∧
  hF.complexLevel.groupMeasure = hF.haarRatio • ℙ ∧ (∀ f, Measurable f → besselU.FixesLeft f → ∫⁻ g,
  f g ∂hF.complexLevel.upperMeasure 0 = hF.haarRatio * ∫⁻ g, f g ∂besselQuotMeasure) ∧ .ofReal
  (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1
```

### `Gauge.lintegral_selfNorm_le`

`src/New/RealPlace/LocalTheorem.lean:117` · src/New (step of the argument)

```lean
/-- Let 𝖬 be Haar and k satisfy `Level.IsPairingKernel` at j ≤ ϱ. The 𝖬-integral of 𝖹_j(x) over the
positions x with (x−1)/g of size 1 is at most (ϱ+1) ∏_{l<ϱ}(fl_l c^{|ι|} Λ^{4600(ϱ+1)})
∬|k|², for θ_{ϱ+1} ∗ ⋯ ∗ θ₀ in both variables. -/
axiom Gauge.lintegral_selfNorm_le [F.groupMeasure.IsHaarMeasure] {k d c} (hK :
  F.IsPairingKernel j k d) (hj : j ≤ 𝔰.ϱ) (e : (∏ l ∈
  .range 𝔰.ϱ, Γ.floorConst l) * ∫⁻ g, ∫⁻ y, ‖k g y‖ₑ ^ 2 ∂F.upperMeasure 0 ∂F.upperMeasure 0 =
  c) : ∫⁻ x in Γ.positionsOfSize, F.selfNorm j k x ∂F.groupMeasure ≤ 𝔰.n * c
```

### `Gauge.formMajorant_sq_le`

`src/New/RealPlace/LocalTheorem.lean:365` · src/New (step of the argument)

```lean
/-- Let 𝖬 be Haar, W cut, W' Bessel and zero off points near at j ≤ ϱ, p a head, x a position,
floor j of mass ≤ V, V ≥ 1. Then 𝓘_j⁺(x)² ≤ σ^s V² 𝖣_j(x), provided σ ≥ 1 or ⟨Wy, W(yx)⟩ ≠ 0
with w_p⁻¹y, w_q⁻¹yx near at j forces vol 𝔤_a(y, yx) ≤ σ for some j < a ≤ ϱ. -/
axiom Gauge.formMajorant_sq_le
    {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureTheory.MeasureSpace A] [P : Place A] {ι : Type} [Fintype ι] {m : ℕ} {𝔰 : Shape} {j : ℕ} {T : Shape.Form 𝔰 A} [IsHermUnit (Shape.Form.splitGram T)] {F : _root_.Level ι T m} {p : ℕ → Aˣ} {q : ℕ → Aˣ} {I : Type} [Fintype I] {W : ↥(Shape.Form.G T) → EuclideanSpace ℂ I} {W' : ↥(Shape.Form.G T) → EuclideanSpace ℂ I} {x : ↥(Shape.Form.G T)} (Γ : Gauge F) (hk : Level.IsCut (ι := ι) (m := m) (F := F) W) (hk' : Place.IsBessel W' (Level.g F)⁻¹) (hj : j ≤ Shape.ϱ 𝔰) (hp : Size.IsHead (𝔰 := 𝔰) (T := T) (S := Gauge.toSize Γ) j p) (hx : x ∈ Level.positions F) [MeasureTheory.Measure.IsHaarMeasure (Level.groupMeasure F)] {σ : ENNReal} {V : ENNReal} (v : Level.FloorMassLe F j V 1) (u : 1 ≤ V) (n : ∀ {y : ↥(Shape.Form.G T)}, W' y ≠ 0 → Level.IsNear F j y) (c : σ < 1 → ∀ (y : ↥(Shape.Form.G T)), Inner.inner ℂ (W y) (W (y * x)) ≠ 0 → Level.IsNear F j ((weylElem j p)⁻¹ * y) → Level.IsNear F j ((weylElem j q)⁻¹ * (y * x)) → ∃ (a : Fin (Shape.ϱ 𝔰)), j ≤ (↑a : ℕ) ∧ (MeasureTheory.MeasureSpace.volume : Set A → ENNReal) (Level.floorValues F a y x) ≤ σ) :
  F.formMajorant j p q W W' x ^ 2 ≤ σ ^ F.volumeExponent * V ^ 2 * Γ.selfNormProduct j p q W W' x
```

### `carrierForm_spec`

`src/New/Rows/NaturalFormNear.lean:18` · src/New (step of the argument)

```lean
/-- Let m > 0 be even, and let E have a tame character of weight 0. Then `carrierForm` is rapidly
decreasing, automorphic of every level N, and holomorphic of weight 0 and 3m on the two blocks, for
some order with the positive block first.

The carrier: one fixed form under all twists. -/
axiom carrierForm_spec
    {E : Type} [Field E] [CMType E] [WeilData E] {m : ℕ} [NeZero m] (he : Even m) {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResRing ℂ} (hc : IsTameFor (E := E) 𝔪 c 0 χ) :
  (∀ N, carrierForm E m ∈ rapidOfLevel (signedSpace ..) N)
  ∧ ∃ o, IsPosFirstOrder (1 ⊕ᵥ -1) o ∧ IsAdelicHol o (fun _ ↦ 0 ⊕ᵥ 3 * m) (carrierForm E m)
```

### `Data.seesaw`

`src/New/Seesaw/SeesawTheorem.lean:128` · src/New (step of the argument)

Seesaw identity for a chain of theta lifts: a non-zero c ∈ ℂ such that, for every twist ϑ, some good datum Ψ gives ι(𝒫(cφ)) = B^Ψ φ for all ramified columns φ.

Cited by the repository: B. Wang, Global theta lifting and periods associated to nilpotent orbits, 2025 (module doc 'Related work' for 'Seesaw identity for a chain of theta lifts'; REFERENCES.md row: B. Wang Peng Jun, Global theta lifting and automorphic periods associated to nilpotent orbits); Gomez–Zhu, Local theta lifting of generalized Whittaker models, 2014 (same related work); Gan–Ichino, The Gross–Prasad conjecture and local theta correspondence, 2016 (same related work); Gross, Algebraic modular forms, 1999 (module doc 'Related work' for the paragraph 'Unfolded periods as finite sums with controlled denominators'; REFERENCES.md rows: Gross, Algebraic modular forms, Israel J. Math. 113 (1999) [61-93])

`REFERENCES.md`: 'B. Wang Peng Jun, Global theta lifting and automorphic periods associated to nilpotent orbits': compared, place confirmed. 'Gross, Algebraic modular forms, Israel J. Math. 113 (1999)': work found, no place given. 'Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93': place confirmed at second hand. All three rows list `New/Seesaw/SeesawTheorem`. There are no rows for Gomez–Zhu, Gan–Ichino, Hsieh–Namikawa or X. Zhang. ATTRIBUTION.md: no entry for this file.

```lean
/-- The seesaw identity: there is a non-zero complex number c such that for every twist ϑ some good
datum Ψ (`Data.IsGoodDatum`) has ι(𝒫(cφ)) = B^Ψ φ for all ramified columns φ; 𝒫 is the Poincaré
series, ι = `Data.ι` the chain of m theta lifts through the spaces Y_j, and B^Ψ = `Data.Bμ` the
chain
through the definite spaces X_j with finite datum Ψ, restricted to Y_m.

Seesaw identity for a chain of theta lifts. -/
axiom seesaw : ∃ c : ℂˣ, ∀ ϑ, ∃ Ψ, IsGoodDatum ϑ Ψ ∧ ∀ φ,
  ι ϑ (D.poincare ((c.1 • D.ramifiedColumns.subtype) φ)) = Bμ ϑ Ψ φ
```

## Named targets that are not axioms here

These declarations were named in the request, but nothing that the branch keeps uses them once the axioms are in place, so they were deleted: `exchange_theorem`, `Orbital.harish_chandra_degree_and_orbital`, `exists_isWeakBaseChange_of_matching`, `IsTwoFactor.laplace_method`.

## Declarations kept proved because no exact axiom text was found

For these candidates no axiom text matched the original statement exactly in the probe (alpha-equivalence, universe parameters and binder annotations). They keep their original proofs. The check was not relaxed.

- `Data.lineMultiplier_integral_and_small`
- `Filling.Fits.tsum_cutBessel_le`
- `Filling.amplitudeAbs_lt_top_and_cut_le`
- `Filling.lintegral_classCutoff_mul_prod`
- `Filling.tsum_classCutoff_box_le`
- `Grading.integral_besselGroup_unfold`
- `IsHeckeOfType.exists_analyticAt_one_eulerProd`
- `IsHeckeOfType.exists_hasPrimeDensity`
- `Parameters.exists_finitePart_of_isTightFrame`
- `Parameters.norm_jet_le_of_isAdmissibleComb`
- `Space.exists_trace_eq`
- `chain_lemma`
- `exists_baseChange_hasLabel`
- `exists_isWeakBaseChange_of_matching`
- `exists_modKernel_integral_bound`
- `exists_sorted_of_type`
- `exists_step_of_local_char`
- `exists_unfold_constant_term`
- `galRep_of_parahoric_type`
- `rankInner_greenTau`
- `selmerZ1.exists_split_primes_relations`
- `skew_greenTau_labelChar_eq_zero`

## A third-party mapping table, checked against the repository

A table that came with the request for this branch attached a theory of modern number theory to ten declarations. Each label was checked against the declaration, its docstring, its module doc, `GUIDE.md`, `src/New/Main.lean` and `REFERENCES.md`. The checks were made by reading the text; no mathematician reviewed them.

| declaration | area | label in the table | verdict | reason |
|---|---|---|---|---|
| `sphericalCompat_of_odd` | Lib | Shimura-variety cohomology and Galois representations (Langlands–Kottwitz / Shin / Clozel–Harris–Taylor) | partly supported | Supported: the repo classes this as a known result (src/Lib, 'Known result'). In kind, the statement is what the claim names: ℓ-adic Galois representations attached to automorphic eigenforms exist and satisfy local-global compatibility at spherical places (unramified or crystalline, Hodge–Tate weights from κ, Hecke polynomial kills Frobenius). Not supported as stated: (1) The Lean statement is a n… |
| `Data.integral_forms_long` | New | Selmer groups, congruence modules, p-adic Hodge theory (Ribet / Greenberg–Wiles / Kisin) | contradicted | The repo presents this as Theorem C, one of the three main theorems of the new argument (in src/New), not as a wrapper around standard theory. Its proof multiplies two height bounds for the twisted/untwisted volume ratios, both built from new steps, and closes with the product formula. The claimed content is also wrong: the Lean statement is a universally quantified lower bound on covolume plus in… |
| `Data.exists_family_covolumeSq_le` | New | geometry of numbers, adelic lattice reduction (Minkowski II / Siegel reduction) | contradicted | The repo describes this as 'A and B together', a combination of two main theorems of the new argument (short forms, enough forms), not as standard theory plus specialization. The statement asserts the existence of a family of rows (automorphic forms) with linear independence, a dimension bound, an index bound and an upper bound on the squared covolume of their lifts. It contains no 'height ratio';… |
| `Data.ramifiedColumns_fill_rows` | New | Ribet's lemma and level raising | contradicted | The claimed theory (Ribet's lemma, level raising, Hecke-algebra congruences at ramified places) appears nowhere in the statement, its proof or its docs. 'Ramified columns' means only the image of the central-translation operator ∏_{w/π}(1 − z_w) on columns, whose role is a kernel-dimension bound (≤ /s/·dim Col/(N−1)). The proof specializes the second-moment / variance filling lemma Filling.Fits.ex… |
| `exchange_theorem` | New | Siegel–Weil formula, Kudla seesaw, Rallis inner product formula | contradicted | The repo does not present this as standard theory. It sits in src/New, is not tagged 'Known result', and its module doc says that only special cases are known: trivial characters via Siegel–Weil, and O(3), O(1) to Mp(2). Snitz, Erez and Gan–Qiu–Takeda appear only as related work. The Lean statement is also none of the named theorems. (1) Siegel–Weil: no Eisenstein series appears. U(W) has signatur… |
| `Data.exists_besselSystem` | New | Gan–Gross–Prasad theory and Bessel models | contradicted | The statement is local, at a real (infinite) place, about functions on the real group G₁. It does not concern automorphic representations or global period integrals, and it is neither the GGP conjecture/theorem nor a specialization of it. Most of its content is quantitative (cut pair with tail bound, Schur bounds for derivatives, band limits as a SieveSystem, at the data's scales b, f). The proof … |
| `Orbital.harish_chandra_degree_and_orbital` | Lib | Harish-Chandra formal degree and orbital integrals | supported | The claim names the right theory and the right category. The repo labels the result 'Known result' in both the module and the declaration docstrings and cites Harish-Chandra's Discrete Series II Thm 16 (with part I, Thm 3) and Knapp Thm 12.7. The Lean statement is not the general theorem for real Lie groups. It is a special case: only U(p,q), only parameters with gap at least 500n³+10n⁵ (Harish-Ch… |
| `exists_isWeakBaseChange_of_matching` | Lib | Arthur–Clozel / Labesse weak base change U(n) → GL_n | partly supported | Supported: the repo classes this as known background (src/Lib, 'Known result') and cites exactly Labesse (2011 Cor. 5.3; Astérisque 257; Duke 1990) and Arthur–Clozel (1989). The result is a weak base change proved by comparing twisted trace formulas: twisted_trace_identity in the same file shows the twisted trace over E' is proportional to the trace over E for matching functions. Because the group… |
| `IsTwoFactor.laplace_method` | New | Laplace's method (asymptotic upper bound) | contradicted | Only the name matches: the repo calls the lemma 'Laplace's method'. That labels the technique, which is to approximate both coefficients by Gaussians times a phase near 1 and control the tails by decay. The rest of the claim is wrong. (i) The bound runs the other way. The conclusion bounds the near-1 measure by β^{20(n+m)²}·/∫θ dν/, which is a lower bound on /∫θ/; the module says the integrals are… |
| `isEdge_of_isJointHarmonic` | Lib | Hecke spectral expansion / Arthur–Selberg trace formula | contradicted | The category roughly fits: the repo tags this as a known background result and assembles it here from local lemmas. The named theory does not fit. The repo's sources are J.-S. Li's theta lifting for unitary representations with nonzero cohomology, Howe's joint harmonics, and Ichino's Lemma 7.8. The statement is that global theta lifts with joint-harmonic archimedean data carry discrete-series type… |

