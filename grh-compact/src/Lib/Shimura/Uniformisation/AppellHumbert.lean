import Lib.Shimura.AbelianScheme.ThetaFamily
import Lib.General.Geometry.SerreSaturation

/-! Known result: complex uniformisation of PEL abelian varieties, Appell–Humbert and finite class
number. Here the signature is (1,n-1) at one place and definite elsewhere. The torus comes from the
exponential of a compact commutative complex Lie group, and Appell–Humbert is proved only for a very
ample class obeying the parallelogram law. Source: J. S. Milne, Introduction to Shimura Varieties
(2005/2017), Theorem 8.17 and Lemma 5.12; R. Kottwitz, Points on some Shimura varieties over finite
fields, J. AMS 5 (1992) §8; G. Shimura, On analytic families of polarized abelian varieties and
automorphic functions, Ann. Math. 78 (1963); A. Borel, Some finiteness properties of adele groups
over number fields, Publ. IHES 16 (1963); D. Mumford, Abelian Varieties §§1–2; L. Breen, Fonctions
thêta et théorème du cube, LNM 980 (1983). -/
seal Finset.univ Finset.sum Finset.prod

open CategoryTheory CartesianMonoidalCategory Complex Over LineBundle PointFn NormedAddGroup
attribute [-simp] lift_left fst_left snd_left
attribute [local simp] fieldEq DFunLike.ext_iff funext_iff exp_add norm_smul pow
attribute [local simp ←] comp_left exp_nat_mul Pic.pull_picClass
