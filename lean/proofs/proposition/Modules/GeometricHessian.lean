import SpectralHessian

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hessian_geometric (A X : Mat ι) (hA : A.PosDef) (hX : X.IsHermitian) :
    let U := spectralU hA.isHermitian
    let a := hA.isHermitian.eigenvalues
    tracePair X (integratedMix A A X) ≤
      ∑ i, ∑ j, Complex.normSq (basisChange U U X i j)/(Real.sqrt (a i)*Real.sqrt (a j)) := by
  dsimp only
  let U := spectralU hA.isHermitian
  let a := hA.isHermitian.eigenvalues
  let z (i j : ι) := Complex.normSq (basisChange U U X i j)
  let f (i j : ι) (u : ℝ) := z i j/(u*a i+(1-u)*a j)
  have hcont (i j : ι) : ContinuousOn (f i j) (Icc 0 1) := by
    apply continuousOn_const.div
    · fun_prop
    · exact fun u hu => (denom_pos (a i) (a j) (hA.eigenvalues_pos i) (hA.eigenvalues_pos j) u hu).ne'
  have hint (i j : ι) : IntervalIntegrable (f i j) volume 0 1 :=
    (hcont i j).intervalIntegrable_of_Icc zero_le_one
  rw [tracePair_integratedMix _ _ X hA hA]
  have he : (∫ u in (0:ℝ)..1, tracePair X (solveMix u A A X)) =
      ∫ u in (0:ℝ)..1, ∑ i, ∑ j, f i j u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    exact mix_spectral_pair A X hA hX u hu.1 hu.2
  rw [he,intervalIntegral.integral_finsetSum]
  · apply Finset.sum_le_sum
    intro i _
    rw [intervalIntegral.integral_finsetSum (f:=fun j u => f i j u)]
    · apply Finset.sum_le_sum
      intro j _
      change (∫ u in (0:ℝ)..1, z i j/(u*a i+(1-u)*a j)) ≤
        z i j/(Real.sqrt (a i)*Real.sqrt (a j))
      simp only [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (inverse_mean_integral (a i) (a j) (hA.eigenvalues_pos i) (hA.eigenvalues_pos j))
        (Complex.normSq_nonneg _)
    · intro j _
      exact hint i j
  · intro i _
    have hh := IntervalIntegrable.sum Finset.univ (f:=fun j => f i j) (fun j _ => hint i j)
    have hfn : (∑ j : ι, f i j) = (fun u => ∑ j : ι, f i j u) := by
      funext u
      simp
    rw [hfn] at hh
    exact hh

end LiuBound
