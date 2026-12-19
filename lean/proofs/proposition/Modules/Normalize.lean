import GeneralGap
import Target

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma twice_invSqrt (M : Mat ι) (hM : M.PosSemidef) :
    invSqrt ((2:ℝ) • M) = (Real.sqrt 2)⁻¹ • invSqrt M := by
  have h := hM.isHermitian
  have hf : (spectrum ℝ M).Finite := by
    rw [h.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hfin : ((fun x : ℝ => 2*x) '' spectrum ℝ M).Finite := hf.image _
  have hcomp := cfc_comp (fun x : ℝ => x^(-(1/2:ℝ))) (fun x => 2*x) M h.isSelfAdjoint
    (hfin.continuousOn _) (hf.continuousOn _)
  rw [cfc_const_mul_id 2 M h.isSelfAdjoint] at hcomp
  change invSqrt ((2:ℝ) • M) = _
  unfold invSqrt
  rw [←hcomp,←cfc_const_mul (Real.sqrt 2)⁻¹ (fun x : ℝ => x^(-(1/2:ℝ))) M (hf.continuousOn _)]
  apply cfc_congr
  intro x hx
  have hx0 : 0≤x := quasispectrum_nonneg_of_nonneg M hM.nonneg x (spectrum_subset_quasispectrum ℝ M hx)
  change (2*x)^(-(1/2:ℝ)) = (Real.sqrt 2)⁻¹*x^(-(1/2:ℝ))
  rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hx0,invSqrt_scalar 2 (by norm_num)]

lemma geometric_twice (M X : Mat ι) (hM : M.PosSemidef) :
    (1/2:ℝ)*(Matrix.trace (((2:ℝ) • X)*invSqrt ((2:ℝ) • M)*((2:ℝ) • X)*invSqrt ((2:ℝ) • M))).re =
      geometric M X := by
  rw [twice_invSqrt M hM]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.trace_smul,Complex.real_smul]
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  unfold geometric
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp [hn]
  nlinarith [congrArg (fun r : ℝ => r*(Matrix.trace (X*invSqrt M*X*invSqrt M)).re) hs]

lemma vonNeumann_eq {n : ℕ} (A : Mat (Fin n)) (hA : A.IsHermitian) :
    liuVonNeumann2 A = -((Matrix.trace (A*cfc Real.log A)).re / Real.log 2) := by
  have hf : (spectrum ℝ A).Finite := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have he : (fun x : ℝ => x*Real.logb 2 x)=(fun x : ℝ => (Real.log 2)⁻¹*(x*Real.log x)) := by
    funext x
    rw [Real.logb,div_eq_mul_inv]
    ring
  unfold liuVonNeumann2
  rw [he,cfc_const_mul _ _ A (hf.continuousOn _),
    ←entropy_cfc A hA,Matrix.trace_smul,Complex.real_smul,div_eq_mul_inv,mul_comm]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

end LiuBound
