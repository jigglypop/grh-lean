import Lib.DiscreteSeries.Theta.JointHarmonicUnique
import Lib.Weil.Fock.OscillatorPair
import Lib.DiscreteSeries.Rigidity.KernelFixes

/-! Known result: Theta correspondence of discrete series for real unitary dual pairs, and joint
harmonics. Only matched parameters with large gaps are treated, on Fock space. The joint harmonic
exists and is unique up to scalar, its projection is fixed by the partner's projector, and the
projection of every polynomial vector is a compactly supported smoothing of it under the second
group. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990) 913-937; R. Howe, Transcending classical invariant theory, J. Amer. Math. Soc. 2
(1989); A. Paul, Howe correspondence for real unitary groups, J. Funct. Anal. 159 (1998).

This file: Local theta correspondence: positivity, fixed by partner projector, generation by the
joint harmonic. -/

namespace OscillatorPair

variable {R C I} [Fintype R] [Fintype C] [Fintype I] {η} {ε ε' l l' Φ} {T :
  @FockDualPair R C ε ε' I} {π π'}
  (hp : OscillatorPair (η := η) T π π') [Nonempty R] (hΦ : IsJointHarmonic T l l' Φ)
open Finset MeasureTheory Fintype GlModule Matrix.Norms.L2Operator
include hp

omit [Nonempty R] in
/-- If π, π' is an oscillator pair for T, then π', π is one for the data `FockDualPair.swap` T: rows
and columns exchanged, sign −σ, integers γ', γ. -/
lemma swap : OscillatorPair T.swap π' π := by grind [OscillatorPair, T.swap_swap]

include hΦ

variable [Nonempty C]
