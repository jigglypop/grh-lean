import New.DiscreteSeries.TwoFactorSetup
import Lib.Weil.DualPair.ModularDataDecay

/-! Discrete series coefficients near 1 and explicitly large Bessel functions. Near 1 a discrete
series coefficient of U(p,q) is an explicit phase times a real factor in [0,1], with uniform error,
and Laplace's method then gives Bessel functions and restriction periods that are explicitly large
at points of controlled size. The integral formula for coefficients, non-vanishing of periods and
fixed-rank asymptotics for coherent states are known. Related work: Nelson–Venkatesh, The orbit
method and analysis of automorphic forms, 2021; H. He, On the Gan–Gross–Prasad conjecture for
U(p,q), 2017; B. Sun, Matrix coefficients of cohomologically induced representations, 2007.

Part of: Every row pairs with a restriction of explicit level (see New.Exchange.RowsReached).

This file: Period of deep-level Poincaré series equals main term up to explicit error. Explicit
lower bound for oscillating integral of two coefficients over a subgroup. Cauchy matrix of
controlled size at which the phases of a restriction period cancel. -/

open MeasureTheory Matrix Space G EuclideanSpace Fintype Set Measure Subtype U Norms.L2Operator
  ComplexConjugate

open Complex Real HCParam

/-- Laplace's method. Assume `IsTwoFactor`, large gaps h and the stated bounds on B, L, β, h; let
j = (j₁, j₂) have j₁ proper, j₂ continuous, ‖j₂(s)‖ ≤ β+1 if ‖j₁(s)−1‖ ≤ 1, and ν be right
invariant, finite on compacts. Then ν{‖j₁(s)−1‖ ≤ 1} ≤ β^{20(n+m)²}|∫ θ dν|,
θ = `HCParam.laplaceIntegrand`.

Discrete series coefficients near 1 and explicitly large Bessel functions. -/
axiom IsTwoFactor.laplace_method {n m X S} [Fintype n] [Fintype m] [Fintype X] [Group S]
  [TopologicalSpace S] [MeasurableSpace S] [MeasurableMul S] [BorelSpace S] (ν : Measure S)
  [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] {ε l η k τ} {B β : ℝ} {L M h : ℕ} [Nonempty
  n] [Nonempty m] {e : X ⊕ Fin M ≃ n} {j : S →* USign ε × _} {φ} (H : IsTwoFactor l k j τ B e φ)
  (hg : l.HasLargeGap h) (hg' : @HasLargeGap m _ η k h) (hB : 1 ≤ B) (hL : ∀ a, |l a| ≤ L) (hK :
  ∀ a, |k a| ≤ L) (hβ : 10 ^ 12 ≤ β) (hn : card n + card m + L ≤ β) (hh : 10 ^ 30 * ((card n + card
  m) ^ 2 * β.log) ^ 3 ≤ h) (hj : IsProperMap (j · |>.1)) (hj' : Continuous (j · |>.2)) (lip :
  ∀ s, ‖(subOnePair j s).1‖ ≤ 1 → ‖(j s).2.1.1‖ ≤ β + 1) : ν.real {s | ‖(subOnePair j s).1‖ ≤ 1} ≤
  β ^ (20 * (card n + card m) ^ 2) * ‖∫ s, l.laplaceIntegrand k j φ s ∂ν‖

open Finset Lagrange
