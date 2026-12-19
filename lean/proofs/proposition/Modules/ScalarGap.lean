import CentralHessian
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set

namespace LiuBound

noncomputable def binaryGap (t : ℝ) : ℝ :=
  ((1+t)*Real.log (1+t)+(1-t)*Real.log (1-t))/2

noncomputable def binaryGradient (t : ℝ) : ℝ :=
  (Real.log (1+t)-Real.log (1-t))/2

lemma binaryGap_continuous : Continuous binaryGap := by
  unfold binaryGap
  have h₁ := Real.continuous_mul_log.comp (continuous_const.add continuous_id : Continuous fun t : ℝ => 1+t)
  have h₂ := Real.continuous_mul_log.comp (continuous_const.sub continuous_id : Continuous fun t : ℝ => 1-t)
  exact (h₁.add h₂).div_const 2

lemma binaryGap_zero : binaryGap 0=0 := by simp [binaryGap]
lemma binaryGap_one : binaryGap 1=Real.log 2 := by
  unfold binaryGap
  norm_num
lemma binaryGradient_zero : binaryGradient 0=0 := by simp [binaryGradient]

lemma binaryGap_derivative (t : ℝ) (ht : -1<t) (ht' : t<1) :
    HasDerivAt binaryGap (binaryGradient t) t := by
  have hplus : 1+t≠0 := by linarith
  have hminus : 1-t≠0 := by linarith
  have ha : HasDerivAt (fun r : ℝ => 1+r) 1 t := (hasDerivAt_id t).const_add 1
  have hb : HasDerivAt (fun r : ℝ => 1-r) (-1) t := (hasDerivAt_id t).const_sub 1
  have h := ((ha.mul (ha.log hplus)).add (hb.mul (hb.log hminus))).div_const 2
  convert h using 1
  · rfl
  · unfold binaryGradient
    field_simp [hplus,hminus]
    <;> ring

lemma binaryGradient_derivative (t : ℝ) (ht : -1<t) (ht' : t<1) :
    HasDerivAt binaryGradient (1-t^2)⁻¹ t := by
  have hplus : 1+t≠0 := by linarith
  have hminus : 1-t≠0 := by linarith
  have hprod : 1-t^2≠0 := by nlinarith
  have ha : HasDerivAt (fun r : ℝ => 1+r) 1 t := (hasDerivAt_id t).const_add 1
  have hb : HasDerivAt (fun r : ℝ => 1-r) (-1) t := (hasDerivAt_id t).const_sub 1
  have h := ((ha.log hplus).sub (hb.log hminus)).div_const 2
  convert h using 1
  · rfl
  · field_simp [hplus,hminus,hprod]
    <;> ring

end LiuBound
