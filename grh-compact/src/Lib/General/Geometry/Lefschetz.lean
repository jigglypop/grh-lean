import Lib.Shimura.Deformation.DrinfeldLifting
import Lib.General.Geometry.SeparatingPoints
import Lib.Shimura.TraceFormula.MarkedEqDefinite

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Transfer of eigensystems between inner forms of a unitary group differing at a real place
(known result; see Lib.Shimura.Transfer.PELDataExistence).

This file: Reduced closures of points; free finite group actions are étale; Galois covers
generically smooth. Lefschetz local terms of Hecke correspondences rewritten as a sum over marked
pairs. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits RingHom Over Set Scheme IsArtinianRing Pi pullback
  CommRingCat Ideal Quotient Algebra TensorProduct Function Finset Module Spec OverMorphism
  FormallyUnramified LocallyQuasiFinite IsOpenImmersion IsLocalization IsIntegralClosure Fint
variable {S} {b : Spec ⟨ℂ⟩ ⟶ S} {J A : Type} [Finite J] {Z : J → _} (F : ∀ j, A → (Over.mk b ⟶ Z j))

/-- A reduced closed subscheme W of the product over S of the Z_j, with complex points over b
lifting the tuples (F j a)_j and dense in W: their reduced closure. -/
structure ReducedClosure where
  W : _
  incl : W ⟶ ∏ᶜ Z
  point _a : _ ⟶ W
  point_incl a : point a ≫ incl = lift (F · a)
  isClosedImmersion : IsClosedImmersion incl.left
  isSeparatingFamily : IsSeparatingFamily (point · |>.left)

attribute [instance] ReducedClosure.isClosedImmersion

variable {F} (C : ReducedClosure F) {J' Z' F'} [Finite J'] {C' : @ReducedClosure S b J' A _ Z' F'}

instance : IsReduced C.W.left := C.isSeparatingFamily.1

/-- The morphism from the closed subscheme W to the factor Z_j: the inclusion into the product
followed by the j-th projection. -/
def ReducedClosure.proj j := C.incl ≫ Pi.π Z j

@[simp] lemma ReducedClosure.point_comp_proj a j : C.point a ≫ C.proj j =
  F j a := by simp [proj, reassoc_of% point_incl]

instance : Nonempty (ReducedClosure F) := (exists_reduced_closure _).elim fun _ ⟨i, _, c, h, r⟩ ↦
  ⟨.mk (i ≫ _), homMk i, fun a ↦ homMk _ (by simp [reassoc_of% h]), (ext <| h ·), c, r⟩

variable {R : CommRingCat} {W Z : Over (Spec R)} [IsProper W.hom] [IsSeparated Z.hom]
  {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* End W}

attribute [local instance 10] Quotient.field rightAlgebra finitePresentation_of_projective
  IsFinite.of_isProper_of_locallyQuasiFinite finite_of_free

open NumberField Matrix Polynomial LinearMap Nat ModuliPoint QuotientAddGroup
variable {E} [Field E] [CMBase E] {d₀ n} [Fintype n] [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν} {R :
  _} (X : Model n d₀ 𝔑 ν R) [Nonempty n]

/-- If b is supported on regular elements, finitely many marked pairs contribute and, for all
α ∈ O_E^ν, the b-weighted z^h-coefficients of the local terms `localTerm` at 2α sum to 0. -/
def IsNullHecke ν h (b : heckeAlgebra n ℂ 𝔑) := IsRegularHecke b → ∀ α : Fin ν → _, (countTerm True
  b 1).support.Finite ∧ ∑ᶠ x, countTerm True b (localTerm (2 * α) · · |>.coeff h) x = 0

/-- θ occurs in weight h: for every linear combination p of words with p(θ) = 1,
`IsNullHecke` fails in weight h for some b·p(τ), b in the Hecke algebra. -/
def OccursInWeight a ν (θ : SafePlace 𝔑 → ℕ → ℂ) h := ∀ s (c : List _ → ℂ), ∑ L ∈ s,
  c L * (L.map ↿θ).prod = 1 →
  ¬∀ b : heckeAlgebra (Fin a) .., IsNullHecke ν h (b * ∑ L ∈ s, c L • (L.map tauHecke).prod)

attribute [local simp] mul_assoc ratConj_eigenReflection isLevelIso_iff map_smul'
  Matrix.map_sub prod_ne_zero_iff
  eval_prod eval_multiset_prod charpoly_map det_one_sub_smul_eq_prod_roots Nat.card_pi

/-- Let 𝔑 be neat and b in the Hecke algebra, with function f on cosets. If on all deep levels i
of the model the combinations ∑ f(q)[m_α ∘ u_{i,q}] satisfy `IsNullFamily` in weight h
for all α, then `IsNullHecke` holds for b in weight h. -/
lemma Model.isNullHecke_of_isNullFamily (hN : IsNeat n 𝔑) {b : heckeAlgebra _ ℂ 𝔑} {h}
  (hF : ∀ᶠ i in .atTop, ∀ α, IsNullFamily (X.leg i ⟦·.out⟧ ≫ X.m α) (heckeCosetFn b) X.d h) :
  IsNullHecke ν h b := fun hr α ↦ let f := heckeCosetFn b
  have o (c : f.support) := heckeAlgebra.mem_GUPlus_of_ne_zero (by aesop : f c.1.out ≠ 0)
  (hF.and (.all (X.eventually_translate ∅ <| o ·))).exists.elim fun i ⟨hF, ok⟩ ↦ by
  let B (z : GL n E) j := 1 - (2 * α j).val • z.1
  let L x z j := (frameLattice x).comap (realVecAction (B z j)).toAddMonoidHom
  let Q x z j := _ ⧸ (frameLattice x).addSubgroupOf (L x z j)
  have hd {x z} (h : f (γ z x) ≠ 0) j : frameLattice x ≤ L x z j ∧ (B z j).det ≠ 0 ∧
    Nat.card (Q x z j) = ∏ σ : E →+* ℂ, σ (B z j).det := ?_
  let Fx p (t : _ × _) := f (γ t.1 (x p)) ≠ 0 ∧ p.reflection = eigenReflection True t.1 t.2 ∧ ∀ j,
    p.P j ∈ L p.x t.1 j
  choose q hq using X.point_surjective i
  obtain ⟨hF, g⟩ := hF _ _, X.covering i
  extract_lets S at hF
  have ra c {p} z : (act p ⟨_, o c⟩ (2 * α)).IsLevelIso (levelGU _ 𝔑) z p ↔ γ z p.x = c.1 ∧ ratConj
    z p.reflection = p.reflection ∧ ∀ j, p.P j ∈ L p.x z j := by simp +zetaDelta [act,
                      sub_mem_comm_iff, Quotient.mk_eq_iff_out.trans QuotientGroup.leftRel_apply]
  have e c y := by simpa only [*, ← point_leg] using
    (X.point_eq_iff i _ (q y)).trans (exists_congr (ra c))
  choose! r hs un using fun s (h : s ∈ S) ↦ (((e ..).1 h.symm).elim fun z ⟨e, H⟩ ↦
    ((isReflection_eigenReflection (hr (e ▸ (f.3 _).1 s.1.2))).2 _ (ModuliPoint.isReflection _)
    H.1).elim fun μ U ↦ ⟨(z, μ), by grind, fun t a ↦ by grind
    [mul_inv_eq_one.1 (hN.2 (isSignedFrame _) (by simpa [← a.2, QuotientGroup.eq] using e)
    (by simpa [a.1.2] using H.1))]⟩ : ∃! t, Fx (q s.2.1) t ∧ γ t.1 (q s.2.1).x = s.1.1)
  let cl := Quotient.mk (MulAction.orbitRel (GL n E) (MarkedTriple (levelGU n 𝔑) n))
  have fix {p q z t} (hz : p.IsLevelIso _ z q) (h : Fx p t) : Fx q (z * t.1 * z⁻¹, t.2) :=
    have k := heckeAlgebra.heckeCosetFn_conj hz.mem_level ▸ by simpa using h.1
    ⟨k, by simp [← hz.reflection_eq, h.2], fun j ↦ (add_mem_cancel_left
      ((hd k _).1 (hz.sub_mem_lattice j))).1 (by simpa +zetaDelta [-sub_mulVec, mul_sub,
      sub_mul] using realVecAction_mem_frameLattice hz.mem_level.2.1.isIntMatrix (h.2.2 j))⟩
  have H {p q s t} (h : Fx p t) (hs : Fx q s) : cl (p.x, t) = cl (q.x, s) ↔ ∃ w,
    q.IsLevelIso (levelGU _ 𝔑) w {p with P j := realVecAction w (q.P j)} ∧ (w * s.1 * w⁻¹, s.2) =
    t := Quotient.eq.trans (exists_congr fun w ↦ Prod.ext_iff.trans (.symm (and_congr_left fun e ↦
    .trans (by simp [hs.2, h.2, ← e]) (QuotientGroup.eq.symm.trans comm))))
  have hc {p z δ} (e : X.point i p ≫ _ = z) := g.1 δ ▸ (reassoc_of% e) _
  have bij p {t} (h : Fx p t) : {s ∈ S | cl ((q s.2.1).x, r s) = cl (p.x, t)}.BijOn (·.2.1) (.range
    fun u : (∀ j, Q p.x t.1 j) × _ ↦
      X.point i {p with P j := (u.1 j).out} ≫ (X.deck i u.2).asHom) :=
    ⟨fun s ⟨m, a⟩ ↦ ((H h (hs s m).1).1 a.symm).elim fun w ⟨R, e⟩ ↦ let u j : Q .. := ⟦⟨_, (e ▸ fix
    R (hs s m).1).2.2 j⟩⟧; (g.3 ℂ _ _ congr($((hq _ ▸ (X.point_eq_iff i _ {p with P j :=
      (u j).out}).2 ⟨w, R.mem_level, R.reflection_eq, (eq_iff_sub_mem.1 <| u
      · |>.out_eq.symm :)⟩ :).symm).1)).exists.imp' (u, ·) fun _ _ ↦ by ext; tauto,
          fun ⟨c, ⟨y⟩⟩ a ⟨c', ⟨_⟩⟩ b E ↦ by
    cases E
    obtain ⟨w, R, e⟩ := (H (hs _ b.1).1 (hs _ a.1).1).1 (b.2.trans a.2.symm)
    cases hN.2 (isSignedFrame _) R.mem_level R.reflection_eq
    congr 1
    exact Subtype.ext ((hs _ a.1).2.symm.trans (.trans (by simp [← e]) (hs _ b.1).2)),
      fun y ⟨P, E⟩ ↦
    ((point_eq_iff ..).1 (hc (hq y ▸ E :))).elim fun w R ↦ have a := fix R ⟨h.1, by simp [h.2]⟩
    have m := ((e ⟨_, (f.3 _).2 a.1⟩ y).2 ⟨_, rfl, by simp [a.2], a.2.2⟩).symm
    ⟨⟨_, ⟨y⟩⟩, ⟨m,
      un ⟨_, ⟨y⟩⟩ m _ ⟨a, rfl⟩ ▸ (H a h).2 ⟨w, ⟨R.mem_level, R.reflection_eq, by simp⟩, rfl⟩⟩, rfl⟩⟩
  have hP {p t} (h : Fx p t) : (localTerm (2 * α) t.1.1.charpoly t.2).eval 1 = Nat.card (∀ j, Q p.x
    t.1 j) := by simp [hd h.1, B, lieRoots, apply_ite, RingHom.map_det, localTerm,
    (numberedRoots ..).injective]
  obtain ⟨fS, sum⟩ := hF _ (hs · · |>.elim fun h k ↦ ⟨hq _ ▸ X.tangent i _ _ _ _ _ (ok _).1 (hr h.1)
    h.2.1 ((ra ..).2 ⟨k, by simp [h.2]⟩), by simp [hP h, hd h.1]⟩)
  have sup {w} : (countTerm _ b w).support ⊆ _ := fun c hc ↦ ((ite_ne_right_iff.1 hc).imp_right
    left_ne_zero_of_mul).elim fun h₂ h₃ ↦
    ((bij ⟨_, _, 0, h₂, (isReflection_eigenReflection (hr h₃)).1 _⟩ ⟨h₃, by
    simp⟩).surjOn ⟨(0, 1), rfl⟩).imp fun _ ↦ (·.1.imp_right (·.trans (by simp; exact c.out_eq)))
  use (fS.image _).subset sup, Set.indicator_eq_self.2 sup ▸ (finsum_mem_def ..).symm.trans
    (finsum_image_eq_zero_of_fibers fS _ sum (hs · · |>.elim fun a k ↦ by
    rw [countTerm_mk, ite_eq_left (a.2.1 ▸ isSignedFrame _), k, card_congr (bij _ a).equiv,
      Nat.card_range_of_injective, card_prod, cast_mul, hP a, div_div]
    rintro ⟨u⟩ ⟨v⟩ e
    cases (((point_eq_iff ..).1 ((hc e).trans (hc rfl).symm)).elim fun w R ↦
      funext (Quotient.out_equiv_out
      |>.1 <| by simpa [leftRel_apply, neg_add_eq_sub, hN.2 (isSignedFrame _) R.mem_level
                   R.reflection_eq] using! R.sub_mem_lattice ·) : v = u)
    simpa using (g.3 ℂ _ _ congr($(hc e).1)).unique congr($e.1) rfl))
  let F := (realVecAction (B z j)).restrictScalars ℂ
  let G := 1 + -2 • ((realVecAction ((α j).1 • z.1)).restrictScalars ℤ).restrict fun _ ↦
    realVecAction_mem_frameLattice (by
    simpa using! mul_mem (coe_mem_Ô _) <| (heckeAlgebra.mem_GUPlus_of_ne_zero h).2 · ·)
  have hG y : F y.1 = G y := by simp +zetaDelta [mul_smul, map_ofNat]; rfl
  have hf := let c := Module.finBasis ..; show (F.restrictScalars ℝ).det = (G.toMatrix c c).det by
    simp [det_apply', hG, ← det_toMatrix (c.ofZLatticeBasis ℝ), toMatrix_apply].trans_ne (by
    rw [Int.cast_ne_zero, map_add, toMatrix_one, map_smul, det_one_add_smul]; omega)
  obtain ⟨le, dL⟩ := (hG ⟨·, ·⟩ ▸ (G _).2), show F.det = _ by erw [det_restrictScalars,
    det_toLin', ← cmEmbedding.map_det, det_pi (LinearMap.mul ℂ ℂ <| Φ · _)]
  exact ⟨le, (hf <| by simp [det_restrictScalars, dL, ·]), (relIndex_comap_lattice le
    (equivOfDetNeZero _ hf).injective).trans (by simp [dL, prod_embeddings_eq_prod_pairs])⟩
