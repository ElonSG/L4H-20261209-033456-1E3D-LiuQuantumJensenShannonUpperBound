import GeometricHessian
import Endpoint

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def invSqrt (A : Mat ι) : Mat ι :=
  cfc (fun x : ℝ => x^(-(1/2:ℝ))) A

noncomputable def geometric (A X : Mat ι) : ℝ :=
  (Matrix.trace (X*invSqrt A*X*invSqrt A)).re

lemma invSqrt_scalar (a : ℝ) (ha : 0≤a) :
    a^(-(1/2:ℝ))=(Real.sqrt a)⁻¹ := by
  rw [Real.rpow_neg ha,Real.sqrt_eq_rpow]

omit [DecidableEq ι] in
lemma basisChange_conj (U X : Mat ι) (hX : X.IsHermitian) :
    (basisChange U U X).IsHermitian := by
  change (U.conjTranspose*X*U).conjTranspose=_
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    hX.eq]
  simp [basisChange,Matrix.mul_assoc]

lemma trace_diagonal_weight (Y : Mat ι) (hY : Y.IsHermitian) (c : ι → ℝ) :
    (Matrix.trace (Y*diagonal (fun i => (c i:ℂ))*Y*diagonal (fun i => (c i:ℂ)))).re =
      ∑ i, ∑ j, Complex.normSq (Y i j)*c i*c j := by
  let D := diagonal (fun i => (c i:ℂ))
  have he (i : ι) : (Y*D*Y*D) i i = ∑ j, Y i j*(c j:ℂ)*Y j i*(c i:ℂ) := by
    change (Y*diagonal (fun k => (c k:ℂ))*Y*diagonal (fun k => (c k:ℂ))) i i = _
    rw [Matrix.mul_diagonal,Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal]
  change (Matrix.trace (Y*D*Y*D)).re = _
  simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hstar : Y j i=star (Y i j) := (hY.apply j i).symm
  rw [hstar]
  have hh : Y i j * star (Y i j)=(Complex.normSq (Y i j):ℂ) := Complex.mul_conj _
  rw [mul_right_comm (Y i j) (c j:ℂ) _,hh]
  simp only [←Complex.ofReal_mul,Complex.ofReal_re]
  ring

lemma trace_geometric_formula (A X : Mat ι) (hA : A.IsHermitian) (hX : X.IsHermitian) :
    let U := spectralU hA
    let a := hA.eigenvalues
    geometric A X = ∑ i, ∑ j, Complex.normSq (basisChange U U X i j) *
        (a i)^(-(1/2:ℝ))*(a j)^(-(1/2:ℝ)) := by
  dsimp only
  let U := spectralU hA
  let Y := basisChange U U X
  let c := fun i => hA.eigenvalues i^(-(1/2:ℝ))
  let D := diagonal (fun i => (c i:ℂ))
  have hU := spectralU_left hA
  have hUR := spectralU_right hA
  have hS : invSqrt A = U*D*U.conjTranspose :=
    spectralU_cfc hA (fun x : ℝ => x^(-(1/2:ℝ)))
  have hX' : X=U*Y*U.conjTranspose := (basis_change_inverse U U X hUR hUR).symm
  unfold geometric
  have hUR' : U*U.conjTranspose=1 := hUR
  have hU' : U.conjTranspose*U=1 := hU
  conv_lhs => rw [hS,hX']
  have he : (U*Y*U.conjTranspose)*(U*D*U.conjTranspose)*
      (U*Y*U.conjTranspose)*(U*D*U.conjTranspose) =
      U*(Y*D*Y*D)*U.conjTranspose := by
    simp only [Matrix.mul_assoc]
    repeat rw [←Matrix.mul_assoc U.conjTranspose U,hU',Matrix.one_mul]
  rw [he,Matrix.trace_mul_cycle,hU',Matrix.one_mul]
  exact trace_diagonal_weight Y (basisChange_conj U X hX) c

theorem hessian_le_geometric (M X : Mat ι) (hM : M.PosDef) (hX : X.IsHermitian) :
    entropyHessian M X 0 ≤ geometric M X := by
  simp only [entropyHessian,zero_smul,add_zero]
  have h := hessian_geometric M X hM hX
  rw [trace_geometric_formula M X hM.isHermitian hX]
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [invSqrt_scalar _ (hM.eigenvalues_pos i).le,
    invSqrt_scalar _ (hM.eigenvalues_pos j).le, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end LiuBound
