-- HARNESS_TYPE: TYPE_1

import Mathlib.Topology.Sober
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# 제1장: 모노이드 기어 스킴 `MSpec(M)`, 일반점, 이음매, 일반점 줄기

제6편 (`Gear Group Theory/제6편_그로텐디크_기어_스킴/`) 의 정의 6.1–6.3 과 정리 6.1, 6.2 를 제1장의 대수로 적는다.
이름공간은 `Gear.PD.Ch1.Scheme` 이다. 「제k장 …」 의 번호는 제6편 원고의 장 번호이다.

* 정의 6.1 (일반점): `IsGenericPoint η univ` (`closure {η} = univ`). `generic_mem_of_isOpen`,
  `isGenericPoint_of_forall_mem`: 일반점은 비어 있지 않은 모든 열린집합에 속하고, 그런 점은 일반점이다.
* 정의 6.2 (모노이드 기어 스킴): `MPrime M` 은 0 을 가진 가환 모노이드의 소 아이디얼, `basicOpen f` 는 `f` 를 품지
  않는 소 아이디얼의 집합이고 위상은 `basicOpen` 들이 생성한다. `zeroPrime = (0)`.
  `isGenericPoint_zeroPrime`, `eq_zeroPrime_of_isGenericPoint`: `(0)` 은 `MSpec(M)` 의 하나뿐인 일반점이다.
  `principalPrime`, `iInter_principalPrime`: 곱셈 모노이드 `ℕ` 에서 `⋂_p (p) = (0)`.
* 정의 6.3 (그로텐디크 기어 이음매): 구조 `GearSeam`, 구체적인 이음매 `natSeam`.
* 정리 6.1: `GearSeam.inter_nonempty`, `GearSeam.closure_inter`, `GearSeam.seam_nondegenerate`.
* 정리 6.2 (가군 꼴): `eq_zero_of_mk_eq_zero`, `eq_zero_of_generic_stalk`. 정역 위의 비틀림 없는 가군에서 일반점의
  줄기 (0 이 아닌 원소 전체에서의 국소화) 로 가는 사상은 단사이다.
-/

noncomputable section

namespace Gear.PD.Ch1.Scheme

open Set

/-! ## 정의 6.1: 일반점 -/

section GenericPoint

variable {X : Type*} [TopologicalSpace X]

/-- **제6편 제1장 보조정리 1.1.** 일반점은 비어 있지 않은 모든 열린집합에 속한다. -/
theorem generic_mem_of_isOpen {η : X} (hη : IsGenericPoint η (univ : Set X)) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) : η ∈ U :=
  (hη.mem_open_set_iff hU).mpr (by rwa [univ_inter])

/-- **제6편 제1장 보조정리 1.2.** 비어 있지 않은 모든 열린집합에 속하는 점은 일반점이다. -/
theorem isGenericPoint_of_forall_mem {η : X}
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → η ∈ U) : IsGenericPoint η (univ : Set X) := by
  have hd : Dense ({η} : Set X) :=
    dense_iff_inter_open.mpr fun U hU hne => ⟨η, h U hU hne, rfl⟩
  exact hd.closure_eq

end GenericPoint

/-! ## 정의 6.2: 모노이드 기어 스킴 -/

/-- 0 을 가진 가환 모노이드 `M` 의 소 아이디얼: 0 을 품고, 곱을 흡수하고, 1 을 품지 않고, 곱이 들어 있으면 인수
하나가 들어 있다. -/
@[ext]
structure MPrime (M : Type*) [CommMonoidWithZero M] where
  /-- 아이디얼의 원소 전체 -/
  carrier : Set M
  /-- 0 을 품는다. -/
  zero_mem : (0 : M) ∈ carrier
  /-- 곱을 흡수한다. -/
  mul_mem : ∀ {a : M} (b : M), a ∈ carrier → a * b ∈ carrier
  /-- 1 을 품지 않는다. -/
  one_notMem : (1 : M) ∉ carrier
  /-- 곱이 들어 있으면 인수 하나가 들어 있다. -/
  mem_or_mem : ∀ {a b : M}, a * b ∈ carrier → a ∈ carrier ∨ b ∈ carrier

section MSpec

variable {M : Type*} [CommMonoidWithZero M]

/-- 기본 열린집합 `D(f)`: `f` 를 품지 않는 소 아이디얼 전체. -/
def basicOpen (f : M) : Set (MPrime M) := {P | f ∉ P.carrier}

/-- `MSpec(M)` 의 위상: 기본 열린집합들이 생성한다. -/
instance instTopologicalSpaceMPrime : TopologicalSpace (MPrime M) :=
  TopologicalSpace.generateFrom (Set.range (basicOpen (M := M)))

theorem isOpen_basicOpen (f : M) : IsOpen (basicOpen f) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, rfl⟩

variable [NoZeroDivisors M] [Nontrivial M]

/-- 영 아이디얼 `(0)`. 영인자가 없으면 소 아이디얼이다. -/
def zeroPrime : MPrime M where
  carrier := {0}
  zero_mem := rfl
  mul_mem := fun b ha => by
    rw [mem_singleton_iff] at ha ⊢
    rw [ha, zero_mul]
  one_notMem := one_ne_zero
  mem_or_mem := fun h => mul_eq_zero.mp h

/-- **제6편 제1장 보조정리 1.3.** `(0)` 은 모든 소 아이디얼에 들어 있다. -/
theorem zeroPrime_subset (P : MPrime M) : (zeroPrime : MPrime M).carrier ⊆ P.carrier := by
  intro x hx
  rw [show x = 0 from hx]
  exact P.zero_mem

/-- **제6편 제1장 보조정리 1.4.** `(0)` 은 비어 있지 않은 모든 열린집합에 속한다. -/
theorem zeroPrime_mem_of_isOpen {U : Set (MPrime M)} (hU : IsOpen U) (hne : U.Nonempty) :
    (zeroPrime : MPrime M) ∈ U := by
  have h : TopologicalSpace.GenerateOpen (Set.range (basicOpen (M := M))) U := hU
  clear hU
  induction h with
  | basic s hs =>
    obtain ⟨f, rfl⟩ := hs
    obtain ⟨P, hP⟩ := hne
    intro hf
    have hf0 : f = 0 := hf
    rw [hf0] at hP
    exact hP P.zero_mem
  | univ => exact mem_univ _
  | inter s t _ _ ihs iht =>
    exact ⟨ihs (hne.mono inter_subset_left), iht (hne.mono inter_subset_right)⟩
  | sUnion S _ ih =>
    obtain ⟨P, s, hs, hP⟩ := hne
    exact ⟨s, hs, ih s hs ⟨P, hP⟩⟩

/-- **제6편 제1장 정리 1.5.** 영 아이디얼 `(0)` 은 `MSpec(M)` 의 일반점이다. -/
theorem isGenericPoint_zeroPrime :
    IsGenericPoint (zeroPrime : MPrime M) (univ : Set (MPrime M)) :=
  isGenericPoint_of_forall_mem fun _ hU hne => zeroPrime_mem_of_isOpen hU hne

/-- **제6편 제1장 정리 1.5.** `MSpec(M)` 의 일반점은 `(0)` 하나뿐이다. -/
theorem eq_zeroPrime_of_isGenericPoint {P : MPrime M}
    (h : IsGenericPoint P (univ : Set (MPrime M))) : P = zeroPrime := by
  apply MPrime.ext
  ext x
  constructor
  · intro hx
    by_contra hx0
    have hmem : P ∈ basicOpen x :=
      generic_mem_of_isOpen h (isOpen_basicOpen x) ⟨zeroPrime, hx0⟩
    exact hmem hx
  · intro hx
    rw [show x = 0 from hx]
    exact P.zero_mem

end MSpec

/-- 소수 `p` 의 배수 전체 `(p)` 는 곱셈 모노이드 `ℕ` 의 소 아이디얼이다. -/
def principalPrime (p : ℕ) (hp : p.Prime) : MPrime ℕ where
  carrier := {n | p ∣ n}
  zero_mem := dvd_zero p
  mul_mem := fun b ha => Dvd.dvd.mul_right ha b
  one_notMem := hp.not_dvd_one
  mem_or_mem := fun h => (Nat.Prime.dvd_mul hp).mp h

/-- **제6편 제1장 정리 1.6.** 곱셈 모노이드 `ℕ` 에서 `⋂_p (p) = (0)` 이다. -/
theorem iInter_principalPrime :
    (⋂ (p : ℕ) (hp : p.Prime), (principalPrime p hp).carrier) = (zeroPrime : MPrime ℕ).carrier := by
  ext n
  simp only [mem_iInter]
  constructor
  · intro h
    by_contra hn
    have hn0 : n ≠ 0 := hn
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (n + 1)
    have hdvd : p ∣ n := h p hp
    have hpn := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    omega
  · intro hn p hp
    rw [show n = 0 from hn]
    exact dvd_zero p

/-! ## 정의 6.3 과 정리 6.1: 그로텐디크 기어 이음매 -/

/-- **정의 6.3 (그로텐디크 기어 이음매).** 열린 두 차트 `U₀`, `Uinf` 가 공간을 덮고, 일반점 `η` 가 두 차트의
교집합에 속하며, 두 경계 연산자의 합이 일반점의 줄기로 가는 사상 `loc` 에서 0 이 된다. -/
structure GearSeam (X : Type*) [TopologicalSpace X] (R : Type*) [CommRing R]
    (Ω B S : Type*) [AddCommGroup Ω] [Module R Ω] [AddCommGroup B] [Module R B]
    [AddCommGroup S] [Module R S] where
  /-- 안쪽 차트 -/
  U₀ : Set X
  /-- 바깥쪽 차트 -/
  Uinf : Set X
  /-- 안쪽 차트는 열린집합이다. -/
  isOpen_U₀ : IsOpen U₀
  /-- 바깥쪽 차트는 열린집합이다. -/
  isOpen_Uinf : IsOpen Uinf
  /-- 두 차트가 공간을 덮는다. -/
  cover : U₀ ∪ Uinf = univ
  /-- 일반점 -/
  η : X
  /-- `η` 는 일반점이다. -/
  generic : IsGenericPoint η (univ : Set X)
  /-- 일반점은 두 차트의 교집합에 속한다. -/
  mem_inter : η ∈ U₀ ∩ Uinf
  /-- 안쪽 차트의 경계 연산자 -/
  bdyMinus : Ω →ₗ[R] B
  /-- 바깥쪽 차트의 경계 연산자 -/
  bdyPlus : Ω →ₗ[R] B
  /-- 일반점의 줄기로 가는 국소화 -/
  loc : B →ₗ[R] S
  /-- 국소화 상쇄 -/
  cancel : ∀ ω : Ω, loc (bdyMinus ω + bdyPlus ω) = 0

namespace GearSeam

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R]
  {Ω B S : Type*} [AddCommGroup Ω] [Module R Ω] [AddCommGroup B] [Module R B]
  [AddCommGroup S] [Module R S]

/-- 이음매의 교집합은 비어 있지 않다. -/
theorem inter_nonempty (s : GearSeam X R Ω B S) : (s.U₀ ∩ s.Uinf).Nonempty :=
  ⟨s.η, s.mem_inter⟩

/-- 이음매의 교집합의 폐포는 공간 전체이다. -/
theorem closure_inter (s : GearSeam X R Ω B S) : closure (s.U₀ ∩ s.Uinf) = univ := by
  apply univ_subset_iff.mp
  rw [← s.generic.def]
  exact closure_mono (singleton_subset_iff.mpr s.mem_inter)

/-- **정리 6.1 (이음매 비퇴화성).** 이음매의 교집합은 비어 있지 않고 공간에서 조밀하다. -/
theorem seam_nondegenerate (s : GearSeam X R Ω B S) :
    (s.U₀ ∩ s.Uinf).Nonempty ∧ closure (s.U₀ ∩ s.Uinf) = univ :=
  ⟨s.inter_nonempty, s.closure_inter⟩

end GearSeam

/-- **제6편 제2장 예 2.1.** 정의 6.3 을 만족하는 이음매: 공간은 `MSpec(ℕ)`, 두 차트는 공간 전체, 일반점은 `(0)`,
경계 연산자는 `ω ↦ ω` 와 `ω ↦ -ω`, 국소화는 항등 사상이다. -/
def natSeam : GearSeam (MPrime ℕ) ℤ ℤ ℤ ℤ where
  U₀ := univ
  Uinf := univ
  isOpen_U₀ := isOpen_univ
  isOpen_Uinf := isOpen_univ
  cover := union_self univ
  η := zeroPrime
  generic := isGenericPoint_zeroPrime
  mem_inter := ⟨mem_univ _, mem_univ _⟩
  bdyMinus := LinearMap.id
  bdyPlus := -LinearMap.id
  loc := LinearMap.id
  cancel := fun ω => by simp

/-! ## 정리 6.2: 일반점 줄기의 충실성 (가군 꼴) -/

section GenericStalk

variable {R : Type*} [CommRing R] [IsDomain R] {N : Type*} [AddCommGroup N] [Module R N]
  [NoZeroSMulDivisors R N]

/-- **제6편 제3장 보조정리 3.1.** 정역 `R` 위의 비틀림 없는 가군 `N` 의 원소가 일반점의 줄기 (0 이 아닌 원소
전체에서의 국소화) 에서 0 이면 0 이다. -/
theorem eq_zero_of_mk_eq_zero {x : N}
    (h : LocalizedModule.mkLinearMap (nonZeroDivisors R) N x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R)
    (LocalizedModule.mkLinearMap (nonZeroDivisors R) N)).mp h
  rw [Submonoid.smul_def] at hs
  exact (smul_eq_zero.mp hs).resolve_left (nonZeroDivisors.coe_ne_zero s)

/-- **정리 6.2 (일반점 줄기 충실성, 가군 꼴).** 비틀림 없는 가군 `N` 으로 가는 선형 사상 `φ` 가 일반점의 줄기에서
0 이면 `φ = 0` 이다. -/
theorem eq_zero_of_generic_stalk {A : Type*} [AddCommGroup A] [Module R A] (φ : A →ₗ[R] N)
    (h : ∀ a : A, LocalizedModule.mkLinearMap (nonZeroDivisors R) N (φ a) = 0) : φ = 0 := by
  ext a
  exact eq_zero_of_mk_eq_zero (h a)

end GenericStalk

end Gear.PD.Ch1.Scheme

/-! ## 쓰인 공리 -/

