import Mathlib

open Real Set Filter intervalIntegral

namespace LiuBound

private noncomputable def logGap (r : ℝ) : ℝ := r-r⁻¹-2*Real.log r

private lemma logGap_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt logGap (1+r⁻¹^2-2/r) r := by
  have h1 := hasDerivAt_id r
  have h2 := h1.inv (ne_of_gt hr)
  have h3 := Real.hasDerivAt_log (ne_of_gt hr)
  unfold logGap
  convert (h1.sub h2).sub (h3.const_mul 2) using 1
  · funext t; simp [id]
  · simp [id]; ring

private lemma logGap_monotone : MonotoneOn logGap (Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · unfold logGap
    refine (continuousOn_id.sub (continuousOn_id.inv₀ ?_)).sub ?_
    · intro r hr; exact ne_of_gt (lt_of_lt_of_le (by norm_num) hr)
    · exact continuousOn_const.mul (continuousOn_log.mono (fun r hr => by
        exact ne_of_gt (lt_of_lt_of_le (by norm_num) hr)))
  · intro r hr
    have hr' : 0 < r := by rw [interior_Ici] at hr; exact lt_trans zero_lt_one (mem_Ioi.mp hr)
    exact (logGap_deriv r hr').differentiableAt.differentiableWithinAt
  · intro r hr
    have hr' : 0 < r := by rw [interior_Ici] at hr; exact lt_trans zero_lt_one (mem_Ioi.mp hr)
    rw [(logGap_deriv r hr').deriv]
    have he : 1+r⁻¹^2-2/r=(1-r⁻¹)^2 := by ring
    rw [he]
    exact sq_nonneg _

theorem log_ratio_bound (r : ℝ) (hr : 1≤r) : 2*Real.log r≤r-r⁻¹ := by
  have h := logGap_monotone (show (1:ℝ)∈Ici (1:ℝ) from mem_Ici.mpr le_rfl) (show r∈Ici 1 from hr) hr
  simp [logGap] at h
  linarith

end LiuBound
