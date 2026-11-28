import Lib.General.Groups.RatModInt
import Lib.ClassField.Places.ProfiniteGalois

/-! Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Module over Z/l^r with small l-torsion admits primitive relation with prescribed zeros.
Discrete modules with continuous action, restriction, exact sequences, functions on finite sets.
Counting in exact sequences; left exactness of continuous 1-cocycles. Trivialised cocycles:
extension from orbit representatives, corestriction, submultiplicative count in exact sequences.
Additive notation for the multiplicative group of the algebraic closure. -/

open Quotient AddMonoidHom AddSubgroup Classical Function MulAction QZ ZMod

variable {ℓ r k : ℕ} (R Γ : Type) [CommRing R] [Group Γ] [TopologicalSpace Γ]

/-- A discrete Γ-module over R: an R-module with the discrete topology and a continuous R-linear
action of the topological group Γ. -/
structure DiscreteModule where of ::
  {V : Type}
  [addCommGroup : AddCommGroup V]
  [moduleR : Module R V]
  [topologicalSpace : TopologicalSpace V]
  [discrete : DiscreteTopology V]
  ρ : Representation R Γ V
  continuous : Continuous (ρ · ·).uncurry := by
    simp [continuous_prod_of_discrete_right, LinearMap.pi, LinearMap.restrict_apply]; fun_prop

variable {G} [Group G] {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] (M A :
  DiscreteModule R Γ)

/-- The inclusion of a subgroup U in G, as a continuous homomorphism. -/
def subgroupIncl [TopologicalSpace G] (U : Subgroup G) := ContinuousMonoidHom.mk U.subtype

attribute [instance] DiscreteModule.addCommGroup DiscreteModule.moduleR
  DiscreteModule.topologicalSpace DiscreteModule.discrete

attribute [fun_prop] DiscreteModule.continuous

namespace DiscreteModule

instance : CoeSort (DiscreteModule R Γ) Type := ⟨V⟩

/-- For discrete Γ-modules M and A over R, the R-linear maps M → A commuting with the action of
Γ. -/
abbrev Hom := M.ρ.IntertwiningMap A.ρ

/-- The linear map from a discrete Γ-module A to its continuous 1-cocycles sending m to g ↦ gm −
m. -/
abbrev coboundary := (d0 A.ρ).codRestrict (Z1 A.ρ) (by simp [Z1, LinearMap.pi]; fun_prop)

/-- The R-submodule of elements of a discrete Γ-module A fixed by all of Γ. -/
noncomputable abbrev H0 := A.ρ.invariants

/-- The continuous cohomology H²(Γ,A) of a discrete Γ-module A. -/
abbrev H2 := _root_.H2 A.ρ

/-- For a continuous homomorphism φ: G → Γ, the discrete Γ-module A viewed as a discrete
G-module through φ. -/
abbrev restrictAlong {G} [Group G] [TopologicalSpace G] (A : DiscreteModule R Γ) (φ : G →ₜ* Γ) :=
  of (A.ρ.comp φ.1)

variable (U : Subgroup Γ) {M N P : DiscreteModule R Γ}

/-- For a subgroup U of Γ, the discrete Γ-module A viewed as a discrete U-module. -/
abbrev restrictTo := A.restrictAlong (subgroupIncl U)

/-- For a subgroup U of Γ, the restriction map H²(Γ, A) → H²(U, A). -/
abbrev resH2 : A.H2 →ₗ[R] (A.restrictTo U).H2 := pairMapH2 (subgroupIncl U) .id

/-- The linear map H²(Γ,M) → H²(Γ,N) induced by composing cocycles with a Γ-equivariant linear
map M → N. -/
abbrev Hom.mapH2 (ι : M.Hom N) := pairMapH2 (.id Γ) _ ι.isIntertwining

/-- Property of equivariant maps ι: M → N, π: N → P: ι is injective, π is surjective, and the
kernel of π is the image of ι. -/
def IsShortExact (ι : M.Hom N) (π : N.Hom P) := (⇑ι).Injective ∧ (⇑ι).Exact π ∧ (⇑π).Surjective

variable [IsTopologicalGroup Γ] (U : Subgroup Γ) [Finite (Γ ⧸ U)] [DiscreteTopology (Γ ⧸ U)]

/-- For a subgroup U with Γ/U finite and discrete, the discrete Γ-module of functions f: Γ/U → A
with action (gf)(x) = g·f(g⁻¹x). -/
abbrev funModule := of ⟨⟨fun g ↦ .pi fun x : Γ ⧸ U ↦
  A.ρ g ∘ₗ .proj (g⁻¹ • x), by aesop⟩, by aesop (add simp mul_smul)⟩

/-- The Γ-equivariant linear map from A to the A-valued functions on Γ/U sending an element to
the constant function with that value. -/
def const : A.Hom (A.funModule U) := ⟨.const, by tauto⟩

open Fint in
/-- The Γ-equivariant linear map from the A-valued functions on the finite set Γ/U to A sending
f to the sum of its values. -/
noncomputable def sum : (A.funModule U).Hom A :=
    ⟨∑ x, .proj x, by simp [DFunLike.ext_iff, ← map_sum, (MulAction.bijective _).sum_comp]⟩

omit [IsTopologicalGroup Γ]

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (X : Type) [MulAction G X]
  (I : Set G) (V : DiscreteModule R G) (k : ℕ) {A B : DiscreteModule R G} {C ι} {π :
  B.Hom C} {Ω} [Field Ω] {x y : DiscreteUnits Ω} (a : Ω)

/-- Trivialised cocycles: pairs of f : X → V and continuous z : G → V vanishing on I, with g
f(g⁻¹x) = f(x) + z(g) for all g, x. -/
def trivialisedCocycles := ofSub {p : (X → V) × _ | Continuous p.2 ∧ (∀ g x, V.ρ g (p.1 x) = p.1
  (g • x) + p.2 g) ∧ ∀ g ∈ I, p.2 g = 0} ⟨0, by continuity⟩ (by simp_all [Continuous.add]; grind)

/-- For an equivariant map u : A → B, the additive map between the groups
`DiscreteModule.trivialisedCocycles` of A and B that composes both components of a pair of functions
with u. -/
def trivialisedCocycles.map (u : A.Hom B) :
  A.trivialisedCocycles X I →+ B.trivialisedCocycles X I := .mk' (fun p ↦
  ⟨p.1.map (u ∘ ·) (u ∘ ·), p.2.imp (by fun_prop) (by simp_all [← u.isIntertwining])⟩) (by simp)

variable {X I}

@[ext] lemma _root_.DiscreteUnits.ext : x.toMul.1 = y.toMul.1 → x = y := Units.ext

/-- A non-zero element a of the field Ω, viewed as an element of the additively written
multiplicative group `DiscreteUnits` Ω. -/
def _root_.DiscreteUnits.ofNeZero : a ≠ 0 → DiscreteUnits Ω := .mk0 a

@[simp] lemma _root_.DiscreteUnits.val_ofNeZero h : (DiscreteUnits.ofNeZero a h).toMul.1 = a := rfl

variable (x) {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] {K} [Field K] [Algebra K Ω]
  [SMulCommClass Γ K Ω]

@[simp] lemma _root_.DiscreteUnits.val_unitsRep (g : Γ) : (unitsRep g x).toMul.1 = g • x.toMul :=
  rfl

@[simp] lemma _root_.DiscreteUnits.val_ofBase a : (DiscreteUnits.ofBase Γ Ω a).1.toMul.1 =
  algebraMap K Ω a.toMul.1 := rfl

lemma _root_.DiscreteUnits.exists_nsmul [IsAlgClosed Ω] {n} (hn : n ≠ 0) : ∃ y, n • y = x :=
  (IsAlgClosed.exists_pow_nat_eq _ hn.pos).rec (⟨.ofPow _ · hn ·, DiscreteUnits.ext ‹_›⟩)
