import MixLinear
import Mathlib.Analysis.Calculus.Deriv.Slope

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set Filter MeasureTheory intervalIntegral Topology

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem log_entry_hasDerivAt (M X : Mat ι) (s : Set ℝ) (hs : IsOpen s)
    (hp : ∀ t ∈ s, (M+t • X).PosDef) (t : ℝ) (ht : t∈s) (i j : ι) :
    HasDerivAt (fun r : ℝ => cfc Real.log (M+r • X) i j)
      (integratedMix (M+t • X) (M+t • X) X i j) t := by
  let g (r : ℝ) := integratedMix (M+r • X) (M+t • X) X i j
  have hg : ContinuousOn g s := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hM : Continuous (fun r : s => M+(r : ℝ) • X) := by fun_prop
    have hh := continuous_integratedMix (Z:=s) (fun r : s => M+(r : ℝ) • X)
      (fun _ => M+t • X) (fun _ => X) hM continuous_const continuous_const
      (fun r => hp r r.property) (fun _ => hp t ht)
    exact hh.matrix_elem i j
  have hg' : ContinuousAt g t := hg.continuousAt (hs.mem_nhds ht)
  rw [hasDerivAt_iff_tendsto_slope]
  have hn : ∀ᶠ r in 𝓝[≠] t, r∈s := mem_nhdsWithin_of_mem_nhds (hs.mem_nhds ht)
  have hne : ∀ᶠ r in 𝓝[≠] t, r≠t := self_mem_nhdsWithin
  apply (hg'.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hn,hne] with r hr hrt
  have hd := congrArg (fun A : Mat ι => A i j) (line_log_difference M X r t (hp r hr) (hp t ht))
  change cfc Real.log (M+r • X) i j - cfc Real.log (M+t • X) i j =
    (r-t) • g r at hd
  rw [slope_def_module]
  change g r = (r-t)⁻¹ • (cfc Real.log (M+r • X) i j - cfc Real.log (M+t • X) i j)
  rw [hd,inv_smul_smul₀ (sub_ne_zero.mpr hrt)]

end LiuBound
