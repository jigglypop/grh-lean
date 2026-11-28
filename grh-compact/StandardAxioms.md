# Axioms of this branch

Stage: commit 1, src/Lib bottlenecks only (src/New and src/Main.lean unchanged).

This branch replaces the proofs of the declarations listed below by `axiom` declarations with the same statements, then deletes every declaration that the five theorems of `src/Main.lean` no longer reach. Structures, classes, inductive types, instances and declarations with automation attributes (`simp`, `ext`, `norm_cast`, `fun_prop`, `grind`, …) were kept even when unreachable.

The file name follows the request that produced the branch; not every entry is a standard result. The repository divides its code into `src/Lib`, "background results, classed as known in the literature, that Mathlib lacks", and `src/New`, "the set-up and the steps of the argument" (README). Each entry below says which side it comes from.

- 23 axioms from `src/Lib`.
- 0 axioms from `src/New`.

## How the axioms were chosen

The dependency graph was read from the compiled `.olean` files and the `.ilean` reference data of the unmodified build. Each theorem was split into a statement node and a proof node. A dominator tree was computed from the five theorems of `src/Main.lean` together with the kept declarations above. A theorem was axiomatized when its proof was the only route to at least 100 lines of code (a "disjoint bottleneck"). The selection was then repeated on the reduced graph, so that code shared by two proofs is counted once both proofs are cut.

Lean creates some constants in the first module that needs them, inside the declaration being elaborated: equation lemmas (`f.eq_1`, `f.eq_def`), congruence lemmas (`f.congr_simp`), the auxiliary forms of simp lemmas (`h._simp_1`), match splitters. Later modules reuse the copy they import. If the declaration that created a copy is deleted, the next user creates it again, and the auxiliary constants of that user are numbered differently, so its proof term changes. The graph therefore also links every use of such a constant to the declaration that created each copy the user can see, and the creator of `h._simp_N` to the creators of the visible `h._simp_j`, j < N. A creator found only through the text of a proof is linked through that proof. Where no creator could be found, a use keeps the whole module. A proof that a kept declaration needs in this way is never axiomatized.

## How the statements were checked

`axiom` and `theorem` do not take section variables in the same way. An axiom takes only the variables its statement mentions, while a theorem also takes `include`d hypotheses and the instance arguments it needs. Copying the statement text could therefore produce a stronger axiom. Each axiom text was checked in Lean twice:

1. Before editing, the candidate text was elaborated next to the original theorem, in the original scope, with the package options. It was compared with the original statement by `Expr.eqv` (alpha-equivalence), equality of universe parameters, and a fingerprint of binder annotations. A declaration was axiomatized only if all three matched. Declarations without such a text keep their proofs and are listed at the end.
2. After the build, a Lean script read the `.olean` files of the original build and of this build with `readModuleData`. It compared them module by module, so that a constant copied into several modules is compared with its own copy.

- Axioms checked: 23 of 23 (type `Expr.eqv`, universe parameters equal, binder annotations equal).
- Other declarations compared and unchanged: 47617 (same kind and type; definitions also same value). Definitions whose value changed: 0. Problems (kind or type changed, axiom mismatch): 0.
- `src/New`, `src/Main.lean`, `src/Statements.lean`: 17660 constants, among them 15358 theorems. Proofs that differ from the original (`Expr.eqv`): 0. Types, values or proofs that differ with binder names and annotations compared (`Expr.equal`): 35. Constants that the original modules did not have: 0.
- `src/Lib`: proofs of kept theorems that differ from the original: 0; constants that the original modules did not have: 0.
- Declarations deleted: 4632 (constants, including generated ones), and 39 files.

Every axiom is therefore a theorem of the unmodified repository, with the same statement. The axioms are consistent relative to that repository.

The 35 entries that differ under `Expr.equal` differ only in binder names: 28 constants were compared binder by binder. Every differing name is the hygienic name of an instance argument (`inst._@…_hygCtx._hyg.N`), and on this branch it is a binder name of an axiom statement. An axiom statement is elaborated anew from its text, so its anonymous instance arguments get new hygienic names. The kernel does not see binder names: these terms are alpha-equivalent (`Expr.eqv`) to the originals.

`#print axioms` (via `Lean.collectAxioms`):

- `riemannHypothesis`: `propext`, `Classical.choice`, `Quot.sound` and 15 of the axioms below; `sorryAx`: no; unexpected axioms: none.
- `riemannZeta_eq_zero_re`: `propext`, `Classical.choice`, `Quot.sound` and 15 of the axioms below; `sorryAx`: no; unexpected axioms: none.
- `LFunction_ne_zero_of_half_lt_re`: `propext`, `Classical.choice`, `Quot.sound` and 15 of the axioms below; `sorryAx`: no; unexpected axioms: none.
- `LFunction_eq_zero_re`: `propext`, `Classical.choice`, `Quot.sound` and 15 of the axioms below; `sorryAx`: no; unexpected axioms: none.
- `LFunction_eq_zero_re_of_isPrimitive`: `propext`, `Classical.choice`, `Quot.sound` and 15 of the axioms below; `sorryAx`: no; unexpected axioms: none.

8 of the axioms below are not used by the five theorems: `Model.exists_galois_rep`, `exists_kolyvagin_cocycles`, `finite_padic_cohomology`, `exists_model`, `nonempty_universalFamily`, `exists_occursInWeight`, `exists_pel`, `LineBundle.IsProjEmbedding.nonempty_uniformisation`. They are axioms because declarations that the branch keeps for other reasons (instances, simp lemmas and other automation, or proofs that create constants that kept proofs use) use their statements.

## List

"Solo" is the number of code lines (non-blank, non-comment) that only this proof needed when it was selected. "Restore" is what restoring this one proof would add back with all other axioms in place.

| # | axiom | original file:line | area | "Known result" in its docs | solo | restore |
|---|---|---|---|---|---|---|
| 1 | `Space.IsForm.norm_le_of_firstMinimum_lt` | `src/Lib/Adelic/CuspForms/CuspStep.lean:75` | Lib | yes | 125 | 126 |
| 2 | `exists_prime_modEq_one_log_mem` | `src/Lib/Analytic/Primes/AuxiliaryPrimes.lean:65` | Lib | yes | 181 | 181 |
| 3 | `exists_entireL_quadTwist_ne_zero` | `src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:189` | Lib | yes | 169 | 259 |
| 4 | `IsPotCrys.relIndex_dvd_of_orthogonal` | `src/Lib/ClassField/LocalDuality/CrystallineDuality.lean:58` | Lib | yes | 121 | 125 |
| 5 | `Model.exists_galois_rep` | `src/Lib/Cohomology/PointClass/GaloisRep.lean:218` | Lib | yes | 2844 | 5039 |
| 6 | `exists_kolyvagin_cocycles` | `src/Lib/Cyclotomic/Kolyvagin/ComponentBound.lean:57` | Lib | yes | 116 | 116 |
| 7 | `exists_length_shaOdd_le` | `src/Lib/Cyclotomic/OddSha/OddShaBound.lean:63` | Lib | yes | 141 | 141 |
| 8 | `Orbital.harish_chandra_degree_and_orbital` | `src/Lib/DiscreteSeries/Character/FormalDegree.lean:258` | Lib | yes | 333 | 411 |
| 9 | `exists_near_max` | `src/Lib/DiscreteSeries/Holomorphic/NearMaximum.lean:22` | Lib | yes | 152 | 152 |
| 10 | `exists_branching_matrix` | `src/Lib/GLn/Branching/Branching.lean:224` | Lib | yes | 132 | 148 |
| 11 | `twisted_trace_identity` | `src/Lib/GaloisRep/BaseChange/BaseChangeEigenchar.lean:30` | Lib | yes | 310 | 310 |
| 12 | `sphericalCompat_of_odd` | `src/Lib/GaloisRep/Main/AvatarCompatibility.lean:104` | Lib | yes | 340 | 356 |
| 13 | `finite_padic_cohomology` | `src/Lib/PadicComparison/CrystallineFrobenius/CrystallineCohomology.lean:46` | Lib | yes | 1164 | 2177 |
| 14 | `isFiniteTypeAt_char` | `src/Lib/PadicHodge/Characters/LocalCharacters.lean:25` | Lib | yes | 164 | 164 |
| 15 | `local_clauses_of_trace_limit` | `src/Lib/PadicHodge/Limit/LocalLimit.lean:19` | Lib | yes | 282 | 490 |
| 16 | `Lift.KummerChart.JumpLattice.frame_theorem` | `src/Lib/PadicHodge/WachKisin/FrameTheorem.lean:46` | Lib | yes | 101 | 301 |
| 17 | `exists_model` | `src/Lib/Shimura/IntegralModel/ModelExistence.lean:21` | Lib | yes | 361 | 1054 |
| 18 | `nonempty_universalFamily` | `src/Lib/Shimura/ThetaModuli/UniversalFamily.lean:152` | Lib | yes | 739 | 1430 |
| 19 | `exists_occursInWeight` | `src/Lib/Shimura/Transfer/PELDataExistence.lean:118` | Lib | yes | 314 | 314 |
| 20 | `exists_pel` | `src/Lib/Shimura/Transfer/PELDataExistence.lean:235` | Lib | yes | 108 | 108 |
| 21 | `LineBundle.IsProjEmbedding.nonempty_uniformisation` | `src/Lib/Shimura/Uniformisation/UniformisationExists.lean:192` | Lib | no | 140 | 142 |
| 22 | `siegel_weil` | `src/Lib/SiegelWeil/Formula/SiegelWeilFormula.lean:15` | Lib | yes | 292 | 292 |
| 23 | `isEdge_of_isJointHarmonic` | `src/Lib/Weil/Lift/Edge.lean:113` | Lib | yes | 250 | 328 |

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

### `exists_prime_modEq_one_log_mem`

`src/Lib/Analytic/Primes/AuxiliaryPrimes.lean:65` · src/Lib (background)

Known result (weak form of Siegel-Walfisz; Montgomery–Vaughan 2007, Cor. 11.19): for large W there is a prime p ≡ 1 mod M^k (4 ∣ M, k ≥ 2, M^k ≤ W^A) with log p ∈ [U, U+W] for every U ∈ [W, W^A]. It gives no asymptotic count.

Cited by the repository: Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Cor. 11.19

`REFERENCES.md`: compared, place confirmed: `Lib/Analytic/Primes/AuxiliaryPrimes` is listed in three rows, all 'compared, place confirmed' ('Montgomery, Vaughan, Multiplicative Number Theory I'; 'Montgomery, Vaughan, Multiplicative Number Theory I, 2007'; 'Montgomery–Vaughan, Multiplicative Number Theory I, 2007'). ATTRIBUTION.md: no entry.

```lean
/-- Let M > 0 be a multiple of 4 and A natural. For large W, all k ≥ 2 with M^k ≤ W^A and all U in
[W, W^A], there is a prime p ≡ 1 mod M^k with U ≤ log p ≤ U + W.

Known result: A prime in a long window (weak form of the Siegel-Walfisz theorem). -/
axiom exists_prime_modEq_one_log_mem (M A : ℕ) [NeZero M] (hM : 4 ∣ M) : ∀ᶠ W : ℝ in atTop, ∀ k > 1,
  M ^
  k ≤ W ^ A → ∀ U ∈ Icc W (W ^ A), ∃ p, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ .log p ∈ Icc U (U + W)
```

### `exists_entireL_quadTwist_ne_zero`

`src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:189` · src/Lib (background)

For a unit class a mod N whose primes are ≡ 7 mod 8 and prime to N, some prime d ≡ a has entireL(ξ·(·/d)) ≠ 0 for every ξ mod N on re s ≥ β (β > 1/2), |im s| ≤ y.

Cited by the repository: Jutila, On mean values of Dirichlet polynomials with real characters, Acta Arith. 27 (1975) 191-198 (module doc, 'Source:')

`REFERENCES.md`: work found, no place given: the row 'M. Jutila, On mean values of Dirichlet polynomials with real characters, Acta Arith. 27 (1975)' lists `Lib/Analytic/QuadraticTwist/ZeroFreeTwist`. ATTRIBUTION.md has no entry for this file.

```lean
/-- Let β > 1/2, y real, and a a unit mod N whose primes are ≡ 7 mod 8 and prime to N. For some
prime d ≡ a, no L̃(s, ξ·(·/d)), ξ mod N, vanishes on re s ≥ β, |im s| ≤ y; L̃ is `entireL`.

Known result: Zero density for quadratic twists by mean values over real characters. -/
axiom exists_entireL_quadTwist_ne_zero {β} y {a : ZMod N} (hβ : 1 / 2 < β) (ha : IsUnit a) (H :
  ∀ d : Primes, d = a → d.1 % 8 = 7 ∧ N.Coprime d) : ∃ d : Primes, d = a ∧ ∀ ξ s,
  β ≤ re s → |im s| ≤ y → entireL (@quadTwist
  N ξ d _) s ≠ 0
```

### `IsPotCrys.relIndex_dvd_of_orthogonal`

`src/Lib/ClassField/LocalDuality/CrystallineDuality.lean:58` · src/Lib (background)

Index form of the local duality inequality (local Tate duality in degree 1, inequality only) for potentially crystalline lattices: [S : S∩A] divides [Z_f(L') : H∩Z_f(L')] when the cup products with H bound in ℚ̄_ℓ^×.

Cited by the repository: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne, Arithmetic Duality Theorems (2nd ed. 2006), I 2.3, 2.8

`REFERENCES.md`: work found, no place given: rows 'Serre, Galois Cohomology (1997) | work found, no place given' (files Lib/ClassField/LocalDuality/CrystallineDuality, New/Selmer/Corepresentable) and 'Milne, Arithmetic Duality Theorems | work found, no place given' (files Lib/ClassField/GreenbergWiles/GreenbergWilesBound, Lib/ClassField/LocalDuality/CrystallineDuality). The module doc itself gives places (II §5.2 Thm 2 and §5.7; I 2.3, 2.8). ATTRIBUTION.md: no entry for this file.

```lean
/-- Local duality: L, L' potentially crystalline, perfectly paired by b into ℤ_ℓ(1), Γ → G_ℓ an open
embedding, A the image of Z_f(L) in V = L/ℓ^m. If A and S consist of continuous cocycles whose cup
products with H bound in ℚ̄_ℓ^×, then [S : S∩A] divides [Z_f(L') : H∩Z_f(L')]. -/
axiom IsPotCrys.relIndex_dvd_of_orthogonal [IsTopologicalGroup Γ]
    {m} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q :
  L →+ V} (l : IsLinearMap ℤ_[ℓ] q) (e₀ : ∀ g x, q (L.ρ g x) = V.ρ g (q x)) (o : Surjective q) (k :
  q.ker = pPowMultiples L m) {H S : AddSubgroup (Γ → _)} (hZ : ((crysCocycles L.ρ).toAddSubgroup.map
  (q.compLeft Γ)).carrier ∪ S ⊆ Z1 V.ρ) (hH : ∀ s ∈ ((crysCocycles L.ρ).toAddSubgroup.map
  (q.compLeft Γ)).carrier ∪ S, ∃ a, q ∘ a = s ∧ ∀ c ∈ H, (fun x ↦ zmodPowToUnits m (.mk'' (b
  (L'.ρ x.1 (c x.2)) (a x.1)))) ∈ B2 (unitsRep.comp toGp)) : ((crysCocycles L.ρ).toAddSubgroup.map
  (q.compLeft Γ)).relIndex S ∣ H.relIndex (crysCocycles L'.ρ).toAddSubgroup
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

### `exists_length_shaOdd_le`

`src/Lib/Cyclotomic/OddSha/OddShaBound.lean:63` · src/Lib (background)

Bound for the odd part of twisted Tate–Shafarevich groups of a CM field E ⊆ ℚ(ζ_N): one X ≠ 0 with X ≤ 2^{4(N+t+3)^27}·h_E bounds the length of `shaOdd` in O/lⁿ(−e) by v(X), for all l, e < t and n.

Cited by the repository: B. Mazur, A. Wiles, Class fields of abelian extensions of Q, Invent. Math. 76 (1984); C. Greither, Ann. Inst. Fourier 42 (1992), Thm 3.2 (titled in REFERENCES.md: Class groups of abelian fields, and the main conjecture)

`REFERENCES.md`: 'B. Mazur, A. Wiles, Class fields of abelian extensions of Q': work found, no place given. 'C. Greither, Class groups of abelian fields, and the main conjecture': compared, place confirmed. Both rows list `Lib/Cyclotomic/OddSha/OddShaBound`. ATTRIBUTION.md lists only `exists_detecting_points_cocycles` in this file (adapted from Mathlib's `Ideal.card_primesOverFinset_le_finrank`, `Mathlib/NumberTheory/RamificationInertia/Basic.lean`), not this declaration.

```lean
/-- For a CM field E in ℚ(ζ_N), some integer 1 ≤ X ≤ 2^{4(N+t+3)^27}·h_E, h_E the class number,
has length of `shaOdd` in O/lⁿ(−e) at most v(X), for all primes l, 0 ≤ e < t, n,
and characteristic zero discrete valuation rings (O, v) over ℤ_l with all O/l^m finite,
containing a primitive root of unity of order the exponent of (ℤ/N)^×.

Known result: Bound for the odd part of a twisted Tate–Shafarevich group of an abelian CM field. -/
axiom exists_length_shaOdd_le N t [NeZero N] E [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (h : ∀ x, algebraMap E Ω x ∈ cycloField N) : ∃ X ≠ 0, X ≤ 2 ^ (4 * (N + t + 3) ^ 27) * classNumber
  E ∧ ∀ l [_L : ThePrime l] O [CommRing O] [PadicIntegerRing O l], HasEnoughRootsOfUnity O
  (Monoid.exponent (ZMod N)ˣ) → ∀ e < t, ∀ n, Module.length O (shaOdd l E O e n) ≤ addVal O X
```

### `Orbital.harish_chandra_degree_and_orbital`

`src/Lib/DiscreteSeries/Character/FormalDegree.lean:258` · src/Lib (background)

Harish-Chandra (per docstring), for U(p,q) and parameters of gap 500n³+10n⁵: the formal degree equals Weyl's dimension polynomial, and the signed sum over S_n of elliptic orbital integrals of e_λ equals p!q! times the conjugate of the U(n) character of highest weight λ−ρ.

Cited by the repository: Harish-Chandra, Discrete series for semisimple Lie groups II: explicit determination of the characters, Acta Math. 116 (1966), Thm 16; Harish-Chandra, [Discrete series for semisimple Lie groups] part I, Acta Math. 113 (1965), Thm 3; Knapp, Representation Theory of Semisimple Groups (1986), Thm 12.7

`REFERENCES.md`: Not part of the check. Lib/DiscreteSeries/Character/FormalDegree is listed under "Files whose citations were not part of the check" with a star ("A star marks a file that gives places"). Neither Harish-Chandra's Discrete series papers nor Knapp's Representation Theory of Semisimple Groups has a row in the citation table; the Harish-Chandra and Knapp rows there are other works, cited by other files. ATTRIBUTION.md: no entry.

```lean
/-- Harish-Chandra: for λ of gap 500n³+10n⁵ and signature (p,q), deg_λ =
∏_{λ_j<λ_i}(λ_i−λ_j)/∏_{i<n} i!; for x in the torus with distinct entries, (−1)^{pq}
Σ_{σ∈S_n} ∫_G e_λ(g⁻¹(x∘σ)g) dg = p!q!·conj χ(x), χ the character of U(n) of highest weight
λ−ρ.

Known result: Discrete series character on the compact Cartan by orbital integrals; formal
degree. -/
axiom Orbital.harish_chandra_degree_and_orbital {n : Type} [Fintype n] {ε} {l : HCParam ε} [Nonempty
  n] (hg : l.HasLargeGap (10 * Fintype.card n ^ 5)) : l.formalDegree = weylDimensionPoly l ∧ ∀ x,
  x.Injective → (-1) ^ #(oppositePairs ε) * ∑ σ : Perm n, ∫ g, l.dsKernel (g⁻¹ * diagTorus ε (x ∘ σ)
  * g) = #{σ : Perm n | ε ∘ σ = ε} * star (l.compactForm.lowestKType.kTypeChar (diagTorusK x))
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

### `twisted_trace_identity`

`src/Lib/GaloisRep/BaseChange/BaseChangeEigenchar.lean:30` · src/Lib (background)

```lean
/-- Twisted trace identity for a step E'/E: if norm-one elements of integral K are σ-coboundaries
and L ≤ K is open, σ-stable, there are c ≠ 0 and a σ-intertwiner t on base-changed forms with
tr(T't) = c tr T for operators of matching pairs (f, φ). -/
axiom twisted_trace_identity [Fintype n] {σ : Gal(E'/E)} (hσ : σ ≠ 1) [IsStep (E := E) E' μ] κ {K L}
    (hK : K ≤ Kf _ n) (hL : L ≤ K) (oL : L.IsOpen) (σL : L.comap (galoisGf σ) = L) (coh : ∀ s ∈ K,
  twistedNorm (galoisGf σ) (finrank E E') s = 1 → ∃ t ∈ K, galoisGf σ t = s⁻¹ * t) : ∃ c ≠ 0, ∃ t :
  End ℂ _, (∀ g ψ, t (formTranslation _ _ g ψ) = formTranslation _ _ (galoisGf σ g) (t ψ)) ∧ ∃ h,
  ∀ f φ, IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (normKer _ μ) baseChangeGf K f φ →
  ∀ T T', IsOperatorOf ((stdSpace E n).formTranslation κ) (L.comap baseChangeGf) T f → IsOperatorOf
  ((stdSpace ..).formTranslation κ.baseChange) L T' φ → (T' * t.restrict h).trace ℂ _ =
  c * T.trace ℂ _
```

### `sphericalCompat_of_odd`

`src/Lib/GaloisRep/Main/AvatarCompatibility.lean:104` · src/Lib (background)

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

### `isFiniteTypeAt_char`

`src/Lib/PadicHodge/Characters/LocalCharacters.lean:25` · src/Lib (background)

```lean
/-- A continuous ℓ-adic character μ with finite image on inertia at A is of finite type at A
(potentially crystalline above ℓ), has the single jump 0, and X − μ(s) kills every s.

Known result: Characters with finite image on inertia are potentially crystalline of weight 0. -/
axiom isFiniteTypeAt_char :
    ∀ {ℓ : ℕ} [inst : ThePrime ℓ] [inst_1 : PadicIso ℓ] {E : Type} [inst_2 : Field E] [inst_3 : EmbeddedNumberField E] {A : ClosurePlace} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ} {m : Type} [inst_4 : Fintype m] [Unique m],   Continuous (X := Gal(Ω/E)) (Y := (PadicAlgCl ℓ)ˣ) (⇑μ : Gal(Ω/E) → (PadicAlgCl ℓ)ˣ) →     Set.Finite (α := (PadicAlgCl ℓ)ˣ) ((⇑μ : Gal(Ω/E) → (PadicAlgCl ℓ)ˣ) '' (↑(inertiaGroup Gal(Ω/E) A) : Set Gal(Ω/E))) →       have r : Gal(Ω/E) →* GL m (PadicAlgCl ℓ) := MonoidHom.comp (Matrix.GeneralLinearGroup.scalar m) μ;       IsFiniteTypeAt r A ∧ (HasJumpsAt r A fun (x : E →+* ℂ) ↦ {0}) ∧ ∀ (s : Gal(Ω/E)), PolyKillsAt r A s (HSub.hSub (α := Polynomial (PadicAlgCl ℓ)) Polynomial.X ((Polynomial.C : PadicAlgCl ℓ → Polynomial (PadicAlgCl ℓ)) (↑((μ : Gal(Ω/E) → (PadicAlgCl ℓ)ˣ) s) : PadicAlgCl ℓ)))
```

### `local_clauses_of_trace_limit`

`src/Lib/PadicHodge/Limit/LocalLimit.lean:19` · src/Lib (background)

```lean
/-- Let tr r (r continuous, with `IsTraceNondeg`) be a uniform limit of combinations of traces of
continuous representations unramified or crystalline at A, finitely many in all or all with jumps J.
So is r; jump multiplicities and, under coefficientwise uniform convergence, killing polynomials of
bounded degree pass to r.

Known result: Limits of crystalline representations with bounded weights are crystalline. -/
axiom local_clauses_of_trace_limit {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E m I : Type} [Field E]
  [EmbeddedNumberField E] [Fintype m] {r : GalRep ℓ E m} {A} (hr : Continuous r) (hn : IsTraceNondeg
  r) R {R' J} {ι : I → Type} [∀ η, Fintype (ι η)] F [NeBot F] (a J' : ∀ _ _, _) (ρ : ∀ η, ι η →
  PadicRep _ ℓ) (hc : ∀ η i, Continuous (ρ η i).rep) (hU : ∀ η i, IsGoodAt (ρ η i).rep A) (hJ :
  ∀ η i, JumpsRelAt (ρ η i).rep A R' (J' η i)) (hS : Finite I ∨ ∀ η i, HasJumpsAt (ρ η i).rep A J)
  (T : TendstoUniformly (fun η g ↦ ∑ i, a η i * ((ρ η i).rep g).1.trace) (r · |>.1.trace) F) (h' :
  ∀ τ u (x : ∀ _ _, ℕ) (n : ℕ), (∀ η i, R' ((J' η i τ).count u) (x η i)) → F.Tendsto (fun η ↦ ∑ i,
  a η i * x η i) (nhds n) → R ((J τ).count u) n) : IsGoodAt r A ∧ JumpsRelAt r A R J ∧
  ∀ ⦃s N P⦄ ⦃Q : ∀ _ _, _⦄, natDegree P < N → (∀ η i, natDegree (Q η i) < N ∧ PolyKillsAt
  (ρ η i).rep A s (Q η i)) → (∀ l, TendstoUniformly (fun η g ↦ ∑ i, a η i * (Q η i).coeff l *
  ((ρ η i).rep g).1.trace) (fun g ↦ P.coeff l * (r g).1.trace) F) → PolyKillsAt r A s P
```

### `Lift.KummerChart.JumpLattice.frame_theorem`

`src/Lib/PadicHodge/WachKisin/FrameTheorem.lean:46` · src/Lib (background)

Known result (Kisin lattice / Breuil–Kisin module of a crystalline lattice; the module is 'Part of' PeriodMatrixFrame, whose sources are Kisin 2006, Bhatt–Morrow–Scholze 2018 and Cais–Liu 2016): the frame theorem M = A_inf N, the τ^h comparisons with A_inf⊗L, E^h φN ⊂ N, divisibility tests, and spanning by nearly invariant vectors.

Cited by the repository: (via Lib.PadicHodge.WachKisin.PeriodMatrixFrame, to which the module doc points) M. Kisin, Crystalline representations and F-crystals, Progr. Math. 253 (2006), 459–496; (via PeriodMatrixFrame) Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, Publ. IHÉS 128 (2018), 4.26–4.34; (via PeriodMatrixFrame) Cais–Liu, On F-crystalline representations, Doc. Math. 21 (2016)

`REFERENCES.md`: no entry: `Lib/PadicHodge/WachKisin/FrameTheorem` is not listed. The module its doc points to, `Lib/PadicHodge/WachKisin/PeriodMatrixFrame`, has two rows: 'Kisin 2006; Bhatt-Morrow-Scholze 2018', work found, no place given; and 'Kisin, Crystalline representations and F-crystals, Progr. Math. 253 (2006)', compared, place confirmed. Cais–Liu has no row. ATTRIBUTION.md: no entry.

```lean
/-- Frame theorem, h the least bound of |jumps|: M = A_inf N, τ^h M ⊂ A_inf⊗L, τ^h(A_inf⊗L) ⊂ M,
E^h φN ⊂ N. Also: S-linear maps A_inf → S keep relations, crystalline forms test
divisibility in M, and for 3e ≤ p^l, eA ≤ p^l δ the vectors invariant modulo t^A span the
`valueFieldPoints` of φ^l(M) up to p^{4δ}.

Known result: Kisin lattice (Breuil–Kisin module) of a crystalline lattice. -/
axiom frame_theorem : ((∀ (f : _ →ₗ[k.S] k.S) {ι : Type} [Fintype ι] (v : ι → _) (c : ι → Ainf),
  (∀ i, v i ∈ L.valueFieldPoints fracSpan) → ∑ i, c i • v i = 0 → ∑ i, f (c i) • v i = 0) ∧ (∀ l A
  δ, 3 * k.e ≤ p ^ l → k.e * A ≤ p ^ l * δ → ∀ x ∈ L.valueFieldPoints (frobKisinAinf l), p ^ (4 * δ)
  • x ∈ span k.S {y ∈ L.valueFieldPoints (frobKisinAinf l) | ∀ μ ∈ forms, ∀ g : Γ', toGp g.1 • μ y -
  μ y ∈ hodgeFil A}) ∧ L.kisinAinf = span _ L.kisinModule ∧ (∀ μ ∈ crysForms, ∀ y ∈ L.kisinModule,
  ∃ s ∈ k.bicommutant, k.E.1 ^ L.jumpBound • μ y = algebraMap _ _ s) ∧ ∀ d, (∀ {m r}, ainfToBPlus
  d ∣ ainfToBPlus (k.E.1 ^ m * r) → d ∣ r) → ∀ x ∈ kisinAinf, (∀ μ ∈ L.crysForms, k.E.1 ^
  (2 * L.jumpBound) • μ x ∈ BPlus ∙ algebraMap _ _ d) → x ∈ d • kisinAinf) ∧ (∀ x ∈ kisinAinf, tau ^
  L.jumpBound • x ∈ L.ainfLattice) ∧ (∀ x ∈ ainfLattice, tau ^ L.jumpBound • x ∈ L.kisinAinf) ∧
  ∀ x ∈ L.kisinModule, k.frobEUnit 0 ^ L.jumpBound • FrobGroup.φ • x ∈ kisinModule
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

### `isEdge_of_isJointHarmonic`

`src/Lib/Weil/Lift/Edge.lean:113` · src/Lib (background)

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
- `selmerZ1.exists_split_primes_relations`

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

