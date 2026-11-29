import New.Trace.LabelRigidity

/-! Good forms on different unitary groups have equal traces. On the unitary groups U(Y₀) of the
rows and U(W_j), the sources of the single lifts, a Hecke eigensystem admits at most one primitive
cuspidal type at a given prime above g, so good forms on these groups have equal Hecke traces,
determinants, dimension and eigensystems. Transfer between inner forms for representations
supercuspidal at two split places, multiplicity one and unicity of depth-zero types are known, and
equal Hecke traces follow by a simple trace formula. Related work: Harris–Labesse, Conditional base
change for unitary groups, 2004; Labesse, Changement de base CM et séries discrètes, 2011; Latham,
Unicity of types for depth-zero supercuspidal representations, 2017. -/

namespace Data

open Kf Matrix Module Submodule LinearMap Gf Finset SetLike GradeZero Fint
attribute [-instance] instCommRing instSemiring instCommSemiring GradeZero.instRing OneMemClass.one
  AddSubgroupClass.sub
seal eigenPart
variable {P} (D : Data P) {s s'} {V : Space D.E _ s} {V' : Space D.E _ s'}
  [∀ v, (toHCParam s (D.paramW v)).HasGap D.h] [∀ v, (toHCParam s' (D.paramW v)).HasGap D.h] (o :
  D.HasRigidLabels V) (o' : D.HasRigidLabels V')

include o o'

omit o o'

