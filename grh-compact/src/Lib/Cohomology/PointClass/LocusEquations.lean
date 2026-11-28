import Lib.General.Geometry.EtaleCharts

/-! Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
(known result; see Lib.Cohomology.PointClass.GaloisRep).

Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck symbols)
(known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Projective space as functor with standard atlas; a map P^d×P¹ to P^{d+1}. Functions
cutting out the locus where two points agree; basic properties. -/

open CategoryTheory CommAlgCat Fin Ideal MvPolynomial Set MonoidalCategory RingHom

attribute [local simp] mem_span_singleton span_le Units.smul_def _root_.funext_iff

variable (k) [Field k] (d) {A : CommAlg k} {v w : Fin (d + 1) → A} {h : span (range v) = ⊤}

/-- For a field k, projective d-space as the functor sending A to the unimodular vectors in
A^{d+1} modulo units of A. -/
def projSpace : CommAlg k ⥤ Type 1 := by refine ⟨fun A ↦ Quot ((MulAction.orbitRel Aˣ _).comap
  (·.1.1 : @unimodular k _ (d + 1) A → _)), fun f ↦ ↾.map (unimodular.toFunctor.map f) fun _ _ ⟨u,
  h⟩ ↦ ⟨u.map _, by simpa using! congr(f ∘ $h)⟩, ?_, ?_⟩ <;> intros <;> ext ⟨⟩ <;> rfl

variable {k d}

lemma projSpace.exists_isUnit_of_span_eq_top [IsLocalRing A] (h : span (Set.range v) = ⊤) : ∃ i,
  IsUnit (v i) := by simpa [← h] using (IsLocalRing.maximalIdeal.isMaximal A).lt_top.not_ge

/-- For v in A^{d+1} whose entries generate the unit ideal, the point [v_0 : … : v_d] of
projective d-space. -/
def projSpace.mk (v : Fin (d + 1) → A) (h : span (Set.range v) = ⊤) : projSpace k d A :=
  .mk _ ⟨_, h⟩

lemma projSpace.mk_eq_mk_iff_exists_unit {h'} : mk v h = mk w h' ↔ ∃ u : Aˣ, u • v = w :=
  eq_comm.trans Quotient.eq

lemma projSpace.mk_eq_mk_iff_cross_mul {h'} : mk v h = mk w h' ↔ ∀ a b, v a * w b = w a * v b :=
  mk_eq_mk_iff_exists_unit.trans ⟨by
  simp; grind, fun e ↦ have ⟨a, ha⟩ := mem_span_range_iff_exists_fun.1 (h.ge (x := 1) ⟨⟩)
  have E l := by simpa [← mul_assoc, ← Finset.sum_mul, ha] using congr(∑ i, a i * $(e i l))
  ⟨(span_singleton_eq_top.1 (eq_top_mono (by simpa using (⟨_, E ·⟩)) h')).unit, (funext E).symm⟩⟩

/-- For a k-algebra A, an index i and v in A^d, the A-point of projective d-space with
homogeneous coordinates v and 1 inserted at position i. -/
abbrev projSpace.affinePoint i v :=
  @mk k _ d A (i.insertNth 1 v) (span_eq_top_of_isUnit i (by simp))

lemma projSpace.mk_mem_stdChart_iff i : mk v h ∈ Subfunctor.range
  (pointMap (affinePoint (A := of k (MvPolynomial _ k)) i X)) A ↔ IsUnit (v i) :=
  ⟨fun ⟨φ, e⟩ ↦ (mk_eq_mk_iff_exists_unit.1 e).rec (by aesop), fun ⟨u, e⟩ ↦ ⟨⟨ofHom (aeval
  (u⁻¹ • v ∘ i.succAbove))⟩, mk_eq_mk_iff_exists_unit.2 ⟨u, by simp [i.forall_iff_succAbove, ← e]⟩⟩⟩

variable [CharZero k]

variable (k d)

/-- For 0 ≤ i ≤ d, the standard chart of projective d-space where the i-th coordinate is
invertible, on the polynomial ring in d variables. -/
noncomputable def projSpace.stdChart (i : Fin (d + 1)) : EtaleChart d (projSpace k d) :=
  ⟨_, _, X, by simpa using .containsIdentities _,
  fun _ _ _ h ↦ by ext; simpa using mk_eq_mk_iff_cross_mul.1 h (i.succAbove _) i,
  fun _ ↦ Quot.ind (⟨span {·.1.1 i}, fun _ _ ↦ (mk_mem_stdChart_iff i).trans (by simp)⟩)⟩

instance projSpace.hasAtlas : HasAtlas d (projSpace k d) :=
  {exists_finite_charts := ⟨_, stdChart k d, fun _ h ↦ let := h.toField
  Quot.ind (exists_isUnit_of_span_eq_top ·.2 |>.imp (mk_mem_stdChart_iff · |>.2))⟩,
   exists_ideal := by rintro _ ⟨⟨⟨v⟩⟩⟩ ⟨⟨⟨w⟩⟩⟩; exact ⟨⨆
     (a) (b), span {v a * w b - w a * v b}, fun _ _ ↦ mk_eq_mk_iff_cross_mul.trans (by simp)⟩}

variable {k : _} [Field k] {X} {d : _} {R K : CommAlg k} {g : Fin d → R} {x P s}

lemma mem_offPoints_iff [IsSepFunctor X] (l : IsField K) : x ∈ offPoints s K ↔
  ¬@ComesFromPoints _ _ X s K x := ⟨(X.map_id_apply _ x ▸ · _ _ l), fun H _ φ m ⟨z, e, q⟩ ↦
  mem_offDiagonal_of_ne l (H ⟨z, e, ·⟩) _ _ m (map_map_structureMap φ z ▸ q)⟩
