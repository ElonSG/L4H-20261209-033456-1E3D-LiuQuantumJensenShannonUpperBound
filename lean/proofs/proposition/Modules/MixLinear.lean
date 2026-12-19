import MixContinuity

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma solveMix_scale (u r : ℝ) (A B X : Mat ι) :
    solveMix u A B (r • X) = r • solveMix u A B X := by
  ext i j
  simp only [solveMix,unflatten,Matrix.of_apply,Matrix.smul_apply,Matrix.mulVec,dotProduct,flatten]
  simp only [Finset.smul_sum, mul_smul_comm]

lemma integratedMix_scale (r : ℝ) (A B X : Mat ι) :
    integratedMix A B (r • X)=r • integratedMix A B X := by
  ext i j
  simp only [integratedMix,integrateEntries,Matrix.of_apply,solveMix_scale,Matrix.smul_apply]
  exact intervalIntegral.integral_smul r (fun u => solveMix u A B X i j)

lemma line_difference (M X : Mat ι) (s t : ℝ) :
    (M+s • X)-(M+t • X) = (s-t) • X := by
  rw [sub_smul]
  abel

theorem line_log_difference (M X : Mat ι) (s t : ℝ)
    (hs : (M+s • X).PosDef) (ht : (M+t • X).PosDef) :
    cfc Real.log (M+s • X)-cfc Real.log (M+t • X) =
      (s-t) • integratedMix (M+s • X) (M+t • X) X := by
  rw [matrix_log_difference_integral _ _ hs ht]
  change integratedMix (M+s • X) (M+t • X) ((M+s • X)-(M+t • X)) = _
  rw [line_difference,integratedMix_scale]

end LiuBound
