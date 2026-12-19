import ScalarIntegral

open Real Set intervalIntegral

namespace LiuBound

theorem log_divided_difference (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ u in (0:ℝ)..1, (a-b)/(u*a+(1-u)*b)) = Real.log a-Real.log b := by
  by_cases h : a=b
  · subst b
    simp
  have hc : a-b≠0 := sub_ne_zero.mpr h
  have he : (fun u : ℝ => (a-b)/(u*a+(1-u)*b)) =
    fun u => (a-b)*(((a-b)*u+b)⁻¹) := by
    funext u
    rw [div_eq_mul_inv]
    congr 2
    ring
  rw [he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) hc b]
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel]
  have h0 : (0:ℝ) ∉ Set.uIcc b a := by
    intro hz
    exact (not_le_of_gt (lt_min hb ha)) hz.1
  rw [integral_inv h0,Real.log_div ha.ne' hb.ne',smul_eq_mul]
  field_simp [hc]

end LiuBound
