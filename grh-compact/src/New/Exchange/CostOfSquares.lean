import New.Exchange.TriangleNorms
import New.SiegelWeil.AuxPairVanishing
import New.Exchange.TriangleLevelExponent

/-! Set-up for this proof: general results applied to the objects of this proof.

This file: Cost in squares bookkeeping; exchange constants on the data cost one square. -/

namespace Data

open Finset Fintype Modulus MulChar
variable {P} {D : Data P} {n n' N : ℕ} {c c' : D.MFoldTwist → ℂ}

variable (D n c) in
/-- c costs n squares: for each family θ of fit twists (`Data.IsFitFamily`), the family
|c(θ_ι)/c(1)|⁻² has height (`HeightLe`) at most 2n t x^999. -/
def CostsSquares := ∀ θ, D.IsFitFamily θ → HeightLe (n * (2 * D.t * D.x ^ 999)) fun ι ↦
  (‖c (θ ι) / c 1‖ ^ 2 :)⁻¹

