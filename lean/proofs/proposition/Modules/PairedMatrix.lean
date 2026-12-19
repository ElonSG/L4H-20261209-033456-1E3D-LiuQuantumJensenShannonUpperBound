import PairedCFC

open scoped ComplexOrder MatrixOrder
open Matrix Set

namespace LiuBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem paired_matrix_bound (C : Matrix ι ι ℂ) (hC : C.IsHermitian)
    (hspec : ∀ c ∈ spectrum ℝ C, |c|≤1) (t : ℝ) (ht : 0≤t) (ht' : t<1) :
    (1/2 : ℝ) • (Ring.inverse (1+t • C) + Ring.inverse (1-t • C)) ≤
      algebraMap ℝ (Matrix ι ι ℂ) (1-t^2)⁻¹ := by
  classical
  have hf : (spectrum ℝ C).Finite := by
    rw [hC.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ C) := hf.continuousOn _
  have hp (c : ℝ) (hc : c ∈ spectrum ℝ C) : 1+t*c≠0 := by
    have h := (abs_le.mp (hspec c hc)).1
    nlinarith
  have hm (c : ℝ) (hc : c ∈ spectrum ℝ C) : 1-t*c≠0 := by
    have h := (abs_le.mp (hspec c hc)).2
    nlinarith
  have hpos : cfc (fun c : ℝ => 1+t*c) C = 1+t • C := by
    rw [cfc_const_add 1 (fun c : ℝ => t*c) C (hcont _) hC.isSelfAdjoint,
      cfc_const_mul_id t C hC.isSelfAdjoint, map_one]
  have hneg : cfc (fun c : ℝ => 1-t*c) C = 1-t • C := by
    rw [show (fun c : ℝ => 1-t*c)=(fun c => 1+(-t)*c) by funext c; ring,
      cfc_const_add 1 (fun c : ℝ => (-t)*c) C (hcont _) hC.isSelfAdjoint,
      cfc_const_mul_id (-t) C hC.isSelfAdjoint,map_one,neg_smul,sub_eq_add_neg]
  have hF := paired_cfc_bound C hC hspec t ht ht'
  have hF' : cfc (fun c : ℝ => ((1+t*c)⁻¹+(1-t*c)⁻¹)/2) C =
      (1/2 : ℝ) • (Ring.inverse (1+t • C) + Ring.inverse (1-t • C)) := by
    rw [show (fun c : ℝ => ((1+t*c)⁻¹+(1-t*c)⁻¹)/2) =
      (fun c => (1/2)*((1+t*c)⁻¹+(1-t*c)⁻¹)) by funext c; ring]
    rw [cfc_const_mul (1/2) _ C (hcont _),cfc_add C _ _ (hcont _) (hcont _),
      cfc_inv (f:=fun c : ℝ => 1+t*c) (a:=C) hp (hcont _) hC.isSelfAdjoint,
      cfc_inv (f:=fun c : ℝ => 1-t*c) (a:=C) hm (hcont _) hC.isSelfAdjoint,hpos,hneg]
  rw [hF'] at hF
  exact hF

end LiuBound
