import HessianBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma line_pos (M X : Mat ι) (hM : M.PosDef) (hp : (M+X).PosSemidef)
    (hn : (M-X).PosSemidef) (t : ℝ) (ht : -1<t) (ht' : t<1) :
    (M+t • X).PosDef := by
  by_cases h : 0≤t
  · have he : M+t • X = (1-t) • M+t • (M+X) := by
      rw [smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul]
    rw [he]
    exact (hM.smul (sub_pos.mpr ht')).add_posSemidef (hp.smul h)
  · have he : M+t • X = (1+t) • M+(-t) • (M-X) := by
      rw [smul_sub,←add_sub_assoc,←add_smul,add_neg_cancel_right,one_smul,neg_smul,sub_neg_eq_add]
    rw [he]
    exact (hM.smul (by linarith)).add_posSemidef (hn.smul (by linarith))

lemma tracePair_solveMix_cont (A B X : Mat ι) (hA : A.PosDef) (hB : B.PosDef) :
    ContinuousOn (fun u : ℝ => tracePair X (solveMix u A B X)) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc := continuous_solveMix (Z:=Icc (0:ℝ) 1) Subtype.val (fun _ => A) (fun _ => B) (fun _ => X)
      continuous_subtype_val continuous_const continuous_const continuous_const (fun _ => hA)
      (fun _ => hB) (fun u => u.property.1) (fun u => u.property.2)
  exact Complex.continuous_re.comp ((continuous_const.mul hc).matrix_trace)

theorem central_hessian_bound (M X : Mat ι) (hM : M.PosDef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian)
    (t : ℝ) (ht : 0≤t) (ht' : t<1) :
    (entropyHessian M X t + entropyHessian M X (-t))/2 ≤
      (1-t^2)⁻¹ * entropyHessian M X 0 := by
  have hplus := line_pos M X hM hp hn t (by linarith) ht'
  have hminus := line_pos M X hM hp hn (-t) (by linarith) (by linarith)
  simp only [entropyHessian,zero_smul,add_zero]
  rw [tracePair_integratedMix _ _ X hplus hplus,
    tracePair_integratedMix _ _ X hminus hminus,
    tracePair_integratedMix _ _ X hM hM]
  let f (u : ℝ) := tracePair X (solveMix u (M+t • X) (M+t • X) X)
  let g (u : ℝ) := tracePair X (solveMix u (M+(-t) • X) (M+(-t) • X) X)
  let k (u : ℝ) := tracePair X (solveMix u M M X)
  have hf : IntervalIntegrable f volume 0 1 := (tracePair_solveMix_cont _ _ X hplus hplus).intervalIntegrable_of_Icc zero_le_one
  have hg : IntervalIntegrable g volume 0 1 := (tracePair_solveMix_cont _ _ X hminus hminus).intervalIntegrable_of_Icc zero_le_one
  have hk : IntervalIntegrable k volume 0 1 := (tracePair_solveMix_cont _ _ X hM hM).intervalIntegrable_of_Icc zero_le_one
  change ((∫ u in (0:ℝ)..1, f u)+(∫ u in (0:ℝ)..1, g u))/2 ≤
    (1-t^2)⁻¹*(∫ u in (0:ℝ)..1, k u)
  rw [←intervalIntegral.integral_add hf hg,←intervalIntegral.integral_div,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (hf.add hg).div_const 2
  · exact hk.const_mul _
  · intro u hu
    simpa only [f,g,k,neg_smul,sub_eq_add_neg] using paired_quadratic M X hM hp hn hX u t hu.1 hu.2 ht ht'

end LiuBound
