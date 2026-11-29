import Lib.LocalGL.Iwahori.SortedExponents
import Lib.LocalGL.Shintani.ShintaniLifting

/-! Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Depth-zero type induced from determinant characters yields a sorted tame Iwahori
eigenvector. -/

open Matrix Valued IsLocalRing MulChar Fintype Fint Submodule Pi Function Polynomial
attribute [-simp] MulCharClass.map_nonunit

