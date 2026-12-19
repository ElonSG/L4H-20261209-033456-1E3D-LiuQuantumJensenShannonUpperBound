import MeanBound

open Real Set intervalIntegral

namespace LiuBound

theorem inverse_mean_integral (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ u in (0:ℝ)..1, (u*a+(1-u)*b)⁻¹) ≤ (Real.sqrt a*Real.sqrt b)⁻¹ := by
  by_cases h : a=b
  · subst b
    have he : (fun u : ℝ => (u*a+(1-u)*a)⁻¹) = fun _ => a⁻¹ := by
      funext u; congr 1; ring
    rw [he,intervalIntegral.integral_const,←pow_two,Real.sq_sqrt ha.le]
    simp
  have hc : a-b≠0 := sub_ne_zero.mpr h
  have he : (fun u : ℝ => (u*a+(1-u)*b)⁻¹) = fun u => ((a-b)*u+b)⁻¹ := by
    funext u; congr 1; ring
  rw [he,intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) hc b]
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel]
  have h0 : (0:ℝ) ∉ Set.uIcc b a := by
    intro hz
    exact (not_le_of_gt (lt_min hb ha)) hz.1
  rw [integral_inv h0,Real.log_div ha.ne' hb.ne',smul_eq_mul,mul_comm,←div_eq_mul_inv]
  exact reciprocal_log_mean_le a b ha hb h

theorem paired_inverse_bound (t c : ℝ) (ht : 0≤t) (ht' : t<1) (hc : |c|≤1) :
    ((1+t*c)⁻¹+(1-t*c)⁻¹)/2≤(1-t^2)⁻¹ := by
  have habs : |t*c|≤t := by rw [abs_mul,abs_of_nonneg ht]; nlinarith [abs_nonneg c]
  have habs' := abs_le.mp habs
  have hp : 0<1+t*c := by linarith [habs'.1]
  have hn : 0<1-t*c := by linarith [habs'.2]
  have hq : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht') (by linarith : 0<1+t)]
  have hd : 0<1-(t*c)^2 := by nlinarith [mul_pos hp hn]
  have he : ((1+t*c)⁻¹+(1-t*c)⁻¹)/2=(1-(t*c)^2)⁻¹ := by
    rw [show 1-(t*c)^2=(1+t*c)*(1-t*c) by ring]
    field_simp [ne_of_gt hp,ne_of_gt hn]
    ring
  rw [he]
  apply inv_anti₀ hq
  have hsq : (t*c)^2≤t^2 := by
    have h := mul_nonneg (by linarith [habs'.2] : 0≤t-t*c) (by linarith [habs'.1] : 0≤t+t*c)
    nlinarith
  linarith

end LiuBound
