import MatrixIntegral

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma denom_pos (a b : ℝ) (ha : 0<a) (hb : 0<b) (u : ℝ) (hu : u∈Set.Icc 0 1) :
    0 < u*a+(1-u)*b := by
  rcases eq_or_lt_of_le hu.1 with h|h
  · rw [←h]
    simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr hu.2) hb.le)

lemma log_fraction_continuous (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    ContinuousOn (fun u : ℝ => (a-b)/(u*a+(1-u)*b)) (Set.Icc 0 1) := by
  apply continuousOn_const.div
  · fun_prop
  · exact fun u hu => (denom_pos a b ha hb u hu).ne'

theorem matrix_log_difference_integral (A B : Mat ι) (hA : A.PosDef) (hB : B.PosDef) :
    cfc Real.log A-cfc Real.log B =
      integrateEntries 0 1 (fun u => solveMix u A B (A-B)) := by
  let U := spectralU hA.isHermitian
  let V := spectralU hB.isHermitian
  let a := hA.isHermitian.eigenvalues
  let b := hB.isHermitian.eigenvalues
  let F (u : ℝ) : Mat ι := Matrix.of fun i j =>
    (((a i-b j)/(u*a i+(1-u)*b j) : ℝ) : ℂ)*(U.conjTranspose*V) i j
  have hFu : ∀ u ∈ Set.uIcc (0:ℝ) 1, solveMix u A B (A-B)=U*F u*V.conjTranspose := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hh : basisChange U V (solveMix u A B (A-B)) = F u := by
      ext i j
      exact solveMix_difference A B hA hB u hu.1 hu.2 i j
    rw [←hh,basis_change_inverse U V _ (spectralU_right hA.isHermitian) (spectralU_right hB.isHermitian)]
  rw [integrateEntries_congr 0 1 _ _ hFu,integral_conjugated]
  · have he : integrateEntries 0 1 F = basisChange U V (cfc Real.log A-cfc Real.log B) := by
      ext i j
      change (∫ u in (0:ℝ)..1, (((a i-b j)/(u*a i+(1-u)*b j) : ℝ) : ℂ)*
        (U.conjTranspose*V) i j) = _
      rw [intervalIntegral.integral_mul_const]
      have hc : (∫ u in (0:ℝ)..1, (((a i-b j)/(u*a i+(1-u)*b j) : ℝ) : ℂ)) =
          Complex.ofReal (∫ u in (0:ℝ)..1, (a i-b j)/(u*a i+(1-u)*b j)) := by
        exact intervalIntegral.integral_ofReal
      rw [hc,log_divided_difference (a i) (b j) (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)]
      symm
      exact cfc_spectral_difference _ _ U V _ _
        (spectralU_left hA.isHermitian) (spectralU_left hB.isHermitian)
        (spectralU_cfc hA.isHermitian Real.log) (spectralU_cfc hB.isHermitian Real.log) i j
    rw [he,basis_change_inverse U V _ (spectralU_right hA.isHermitian) (spectralU_right hB.isHermitian)]
  · intro i j
    have hh := log_fraction_continuous (a i) (b j) (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)
    have hcont : ContinuousOn (fun u : ℝ => F u i j) (Set.Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn hh).mul continuousOn_const
    exact hcont.intervalIntegrable_of_Icc zero_le_one

end LiuBound
