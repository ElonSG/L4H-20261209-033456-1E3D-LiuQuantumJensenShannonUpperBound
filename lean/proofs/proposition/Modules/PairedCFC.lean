import ScalarIntegral

open scoped ComplexOrder MatrixOrder
open Matrix Set

namespace LiuBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem paired_cfc_bound (C : Matrix ι ι ℂ) (hC : C.IsHermitian)
    (hspec : ∀ c ∈ spectrum ℝ C, |c|≤1) (t : ℝ) (ht : 0≤t) (ht' : t<1) :
    cfc (fun c : ℝ => ((1+t*c)⁻¹+(1-t*c)⁻¹)/2) C ≤
      algebraMap ℝ (Matrix ι ι ℂ) (1-t^2)⁻¹ := by
  classical
  have hfin : (spectrum ℝ C).Finite := by
    rw [hC.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  apply (cfc_le_algebraMap_iff _ _ C (hf := hfin.continuousOn _) (ha := hC.isSelfAdjoint)).mpr
  intro c hc
  exact paired_inverse_bound t c ht ht' (hspec c hc)

end LiuBound
