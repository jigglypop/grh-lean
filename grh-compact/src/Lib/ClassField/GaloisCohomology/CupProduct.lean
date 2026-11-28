import Lib.ClassField.GaloisCohomology.DiscreteUnits

/-! Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

Part of: Local Tate duality in degree 1, as an upper bound for orthogonal groups of cocycles (known
result; see Lib.ClassField.LocalDuality.CrystallineDuality).

This file: Cup product on cocycles, Cartier dual module, annihilators and their orders. -/

noncomputable section


open Function AddSubgroup QuotientAddGroup AddMonoidHom DFunLike Nat DiscreteModule
variable {R R' S} (Γ) [CommRing R] [CommRing R'] [CommRing S] [Group Γ] [TopologicalSpace Γ]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [IsAlgClosed Ω]
  {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The multiplicative group Ω^×, written additively, as a discrete module with its continuous
action of Γ. -/
abbrev unitsModule [IsProGalois Γ K Ω] := of (@unitsRep Γ ..) (continuous_prod_of_discrete_right.2
  fun x ↦ ((isLocallyConstant_smul _).desc (unitsRep · x) _ Units.val_injective).continuous)

instance [Finite A] : Finite (A →+ DiscreteUnits Ω) := .of_equiv _ toMultiplicativeLeft.symm

instance : DivisibleBy (DiscreteUnits Ω) ℤ := @AddGroup.divisibleByIntOfDivisibleByNat _ _
  (divisibleByOfSMulRightSurj _ _ (swap (·.exists_nsmul)))

variable {Γ} (b : A →+ B →+ C)
attribute [local simp] ext_iff LE.le forall_mk funext_iff continuous_prod_of_discrete_right

instance : TopologicalSpace (A →+ B) := ⊥

instance : DiscreteTopology (A →+ B) := ⟨rfl⟩

section

variable (W : DiscreteModule S Γ) (M : DiscreteModule R Γ) (N :
  DiscreteModule R' Γ) (b : M →+ N →+ W) (e : ∀ g x y, b (M.ρ g x) (N.ρ g y) = W.ρ g (b x y))

/-- The cup product Z¹(M) × Z¹(N) → H²(W) of an equivariant pairing b : M × N → W: the class of
(g, h) ↦ b(x(g), g y(h)). -/
def cupProduct : Z1 M.ρ →+ Z1 N.ρ →+ W.H2 := (mk' (fun x ↦ mk' (fun y ↦ (⟨fun p ↦ b (x.1 p.1)
    (N.ρ p.1 (y.1 p.2)), y.2.rec fun _ _ ↦ x.2.imp (by fun_prop) (by aesop)⟩ : Z2 W.ρ)) (by simp))
    (by simp)).compr₂ (mk' _)

variable {W M N}

/-- The cup product of 1-cocycles is anticommutative: y ∪ x for the flipped pairing equals −(x ∪
y) in H²(W). -/
lemma cupProduct_flip : ∀ x y, cupProduct _ _ _ b.flip (swap <| e ·) y x = -cupProduct W M N b e x y
  | ⟨x, _, _⟩, ⟨y, _, _⟩ => eq_iff_sub_mem.2 ⟨fun g ↦ -b (x g) (y g), by fun_prop, by
    simp_all; intros; abel⟩

end

variable [IsProGalois Γ K Ω] (M : DiscreteModule R Γ)

variable {M} {N : DiscreteModule R Γ} [Finite M] [Finite N]
