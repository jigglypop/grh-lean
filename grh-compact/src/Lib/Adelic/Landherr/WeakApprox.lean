import Lib.Adelic.Adeles.MatrixApprox
import Lib.Adelic.Reduction.MinkowskiSecond

/-! Part of: Landherr's Hasse principle for hermitian forms; weak approximation for unitary groups
(known result; see Lib.Adelic.Landherr.Landherr).

This file: Weak approximation for unitary groups over CM fields by a Cayley-type transform. -/

namespace Space

open Matrix Topology Filter G Function Gf RingHom Algebra
variable {E n : Type*} [Field E] [CMType E] [Fintype n] {s} (V : Space E n s)

instance : Infinite (unitary E) := exists_isUnit_sub_star.elim fun z _ ↦ .of_injective ((fun y ↦ ⟨1
  - (y - star y) * y⁻¹, by simp [unitary]; grind [star_eq_zero]⟩) ∘ (Nat.cast · + z)) (by aesop_cat)
