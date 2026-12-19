import LogarithmicMean

open Real Set intervalIntegral

namespace LiuBound

lemma log_difference_le (a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : b≤a) :
    Real.log a-Real.log b ≤ (a-b)/(Real.sqrt a*Real.sqrt b) := by
  let s := Real.sqrt a
  let t := Real.sqrt b
  have hs : 0<s := Real.sqrt_pos.mpr ha
  have ht : 0<t := Real.sqrt_pos.mpr hb
  have hs2 : s*s=a := by rw [←pow_two,Real.sq_sqrt ha.le]
  have ht2 : t*t=b := by rw [←pow_two,Real.sq_sqrt hb.le]
  have hr : 1 ≤ s / t := (le_div_iff₀ ht).mpr (by simpa using Real.sqrt_le_sqrt hab)
  have hl := log_ratio_bound (s / t) hr
  have hlogA : Real.log a=2*Real.log s := by rw [←hs2,Real.log_mul hs.ne' hs.ne']; ring
  have hlogB : Real.log b=2*Real.log t := by rw [←ht2,Real.log_mul ht.ne' ht.ne']; ring
  rw [Real.log_div hs.ne' ht.ne'] at hl
  have hR : s / t - (s / t)⁻¹=(a-b)/(s*t) := by
    rw [inv_div,←hs2,←ht2]
    field_simp
  rw [hR] at hl
  change Real.log a-Real.log b≤(a-b)/(s*t)
  rw [hlogA,hlogB]
  linarith

lemma reciprocal_log_mean_le (a b : ℝ) (ha : 0<a) (hb : 0<b) (hne : a≠b) :
    (Real.log a-Real.log b)/(a-b)≤(Real.sqrt a*Real.sqrt b)⁻¹ := by
  wlog h : b<a generalizing a b
  · have h' : a<b := lt_of_le_of_ne (le_of_not_gt h) hne
    have hh := this b a hb ha (Ne.symm hne) h'
    rw [show (Real.log a-Real.log b)/(a-b)=(Real.log b-Real.log a)/(b-a) by rw [←neg_div_neg_eq]; ring]
    simpa only [mul_comm] using hh
  have he := log_difference_le a b ha hb h.le
  apply (div_le_iff₀ (sub_pos.mpr h)).mpr
  simpa [div_eq_mul_inv,mul_comm] using he

end LiuBound
