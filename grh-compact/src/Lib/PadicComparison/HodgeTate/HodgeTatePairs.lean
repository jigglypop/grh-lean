import Lib.Cohomology.Duality.Contraction
import Lib.PadicComparison.HodgeTate.GenericFibreTests

/-! Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
Lib.PadicComparison.HodgeTate.HodgeTateVectors).

This file: Tests with affine spaces of lifts modulo ξ², contraction class and its powers. -/

noncomputable section

section

open CategoryTheory TensorProduct Functor Ideal PadicTest MonoidalCategory Quotient Submodule ZMod
variable {p} [ThePrime p] (c : PadicTest) (I :
  Ideal c.GenericRing) {S X} [CommRing S] [AddCommMonoid X]

instance (F : ModuleCat S ⥤ ModuleCat S) [F.Additive] : (moduleCoeff F).Additive :=
  instAdditiveComp ..

/-- For submodules κ(d, f) of X indexed by maps of tests f: c → d, the submodule of y such that,
for some a ∈ I, y ∈ κ(d, f) whenever f makes 1 − a a unit. -/
def PadicTest.nearZeros [Module S X] (κ : ∀ {d}, (c ⟶ d) → Submodule S X) : Submodule S X :=
  ⟨⟨⟨{y | ∃ a ∈ I, ∀ d f, IsUnit (mapGeneric f (1 - a)) → y ∈ @κ d f}, fun ⟨a, _⟩ ⟨b, _⟩ ↦
  ⟨1 - (1 - a) * (1 - b), by simp_all [← eq_zero_iff_mem, add_mem]⟩⟩, by aesop⟩, by aesop⟩

variable (Ω) [CommRing.{0} Ω] [Algebra Ω ℂ_[p]]

/-- The functor sending a p-adic test with ring R to R[1/p], a test over Ω with algebra
structure through Ω → ℂ_p. -/
def genericTestOver : PadicTest ⥤ TestOver Ω :=
  ObjectProperty.lift _ (genericAlg ⋙ restrictAlg ..) (·.isTest.localization)

end

open AddCommGrpCat thickeningOver CategoryTheory CliffordAlgebra ExteriorAlgebra HodgeTest TotalH

set_option backward.isDefEq.respectTransparency false

/-- A pair (S, M) of a p-adic test S and the free module M = T^n over T = S[1/p], given by S and
the rank n. -/
structure HodgeTatePair {p k} [Field k] [EmbeddedInQpBar p k] where (test : PadicTest) (rank : ℕ)

seal PadicTest.genericAlg

variable {p k} [Field k] [EmbeddedInQpBar p k] (X : HodgeTatePair) (t : k)

/-- For a pair (S,M), the k-algebra T = S[1/p]. -/
abbrev HodgeTatePair.GenericRing := genericOver X.test

@[simps] instance HodgeTatePair.instCategory :
  Category HodgeTatePair := by refine' @.mk _ {
  Hom X Y := Σ f : X.test ⟶ Y.test,
    (Fin X.rank → X.GenericRing) →ₛₗ[((genericOver.map f).hom : X.GenericRing →+* Y.GenericRing)]
    Y.GenericRing × (Fin Y.rank → Y.GenericRing), id _ := ⟨𝟙 _, ⟨(0, ·), by simp⟩, by simp⟩
  comp f g := ⟨f.1 ≫ g.1, ⟨fun m ↦ (genericOver.map g.1 (f.2 m).1, 0) + g.2 (f.2 m).2, by simp [
    add_add_add_comm]⟩, by simp⟩} .. <;> intros <;> exact congr(⟨_, $(by ext <;> simp [add_assoc])⟩)

/-- The forgetful functor from pairs (S,M) to p-adic tests, sending (f,φ) to f. -/
def HodgeTatePair.toTest : HodgeTatePair ⥤ PadicTest := .mk test (·.1)

/-- The functor (S,M) ↦ (T,M) to the tests of Hodge cohomology, sending (f,φ) to the ring map
induced by f and the second component of φ. -/
def HodgeTatePair.toHodgeTest : HodgeTatePair ⥤ HodgeTest k := by refine ⟨(⟨·.GenericRing, _⟩),
  (⟨_, .snd .. ∘ₛₗ ·.2⟩), ?_, ?_⟩ <;> intros <;> apply HodgeTest.hom_ext <;> aesop

/-- The functor sending a pair (S,M) to the abelian group ⋀_T M, the restriction of the
coefficients of Hodge cohomology. -/
abbrev HodgeTatePair.formCoeff := toHodgeTest ⋙ hodgeCoeff

/-- The coefficient functor `genericCoeff` on p-adic tests, restricted to pairs along (S,M) ↦
S. -/
abbrev HodgeTatePair.scalarCoeff := toTest ⋙ genericCoeff

instance HodgeTatePair.instActF : CoeffAction k scalarCoeff :=
  ⟨.comp ⟨(restrictAlong _).mapEnd _, rfl, by tauto⟩ CoeffAction.act⟩

attribute [local simp] Algebra.algebraMap_eq_smul_one mul_add

/-- The cocycle from Λ = ⋀M to itself that assigns to a morphism (f,(φ₀,φ₁)) the contraction
with φ₀. -/
def HodgeTatePair.contractionCocycle : Cocycle formCoeff formCoeff :=
  ⟨(AddCommGrpCat.uliftFunctor.map <| ofHom <| contraction ·.2 |>.toAddMonoidHom), fun f
  g ↦ have h x : contraction _ x = exteriorMapSnd g.2 (contraction _ x) +
    contraction _ (exteriorMapSnd f.2 x) ∧ exteriorMapSnd (f ≫ g).2 x = exteriorMapSnd g.2
        (exteriorMapSnd f.2 x) := by induction x using left_induction <;> simp_all <;> module
  ext (congrArg _ <| h ·.1 |>.1)⟩

/-- For h ≥ 0, the element of total Ext(Λ,F) that is the h-th Yoneda power of the class of the
contraction cocycle, followed by the projection ε to degree zero. -/
def HodgeTatePair.contractionPow : ℕ → TotalH formCoeff scalarCoeff
  | 0 => .homClass ⟨fun X ↦ AddCommGrpCat.uliftFunctor.map (ofHom (@algebraMapInv _ _ (_ →
    X.GenericRing) ..).toAddMonoidHom), fun _ _ f ↦ ext (congr(⟨$(algebraMapInv_exteriorMap
    (toHodgeTest.map f).2 ·.1)⟩))⟩ | h + 1 => .comp contractionCocycle.cohomClass (contractionPow h)
