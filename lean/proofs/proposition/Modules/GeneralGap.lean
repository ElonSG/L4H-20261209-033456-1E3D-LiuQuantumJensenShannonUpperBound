import ShiftGeometry
import SupportGeometry

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix Set Filter Topology

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma shifted_geometric_le (M X : Mat ι) (hM : M.PosSemidef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian)
    (r : ℝ) (hr : 0<r) : geometric (shiftedMatrix M r) X ≤ geometric M X := by
  rw [trace_shifted_geometry M X hM.isHermitian hX r,trace_geometric_formula M X hM.isHermitian hX]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  let a := hM.isHermitian.eigenvalues
  let z := basisChange (spectralU hM.isHermitian) (spectralU hM.isHermitian) X i j
  change Complex.normSq z*(a i+r)^(-(1/2:ℝ))*(a j+r)^(-(1/2:ℝ)) ≤
    Complex.normSq z*(a i)^(-(1/2:ℝ))*(a j)^(-(1/2:ℝ))
  by_cases he : a i=0 ∨ a j=0
  · have hz : z=0 := spectral_kernel_zero M X hM hp hn hX i j he
    simp [hz]
  · rw [not_or] at he
    have hi := hM.eigenvalues_nonneg i
    have hj := hM.eigenvalues_nonneg j
    have hil : 0<a i := lt_of_le_of_ne hi (Ne.symm he.1)
    have hjl : 0<a j := lt_of_le_of_ne hj (Ne.symm he.2)
    have hin : (a i+r)^(-(1/2:ℝ)) ≤ (a i)^(-(1/2:ℝ)) := by
      rw [invSqrt_scalar _ (by linarith),invSqrt_scalar _ hi]
      exact inv_anti₀ (Real.sqrt_pos.2 hil) (Real.sqrt_le_sqrt (by linarith))
    have hjn : (a j+r)^(-(1/2:ℝ)) ≤ (a j)^(-(1/2:ℝ)) := by
      rw [invSqrt_scalar _ (by linarith),invSqrt_scalar _ hj]
      exact inv_anti₀ (Real.sqrt_pos.2 hjl) (Real.sqrt_le_sqrt (by linarith))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hin (Complex.normSq_nonneg _)) hjn
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg (Complex.normSq_nonneg _) (Real.rpow_nonneg hi _))

lemma gap_positive_mean (M X : Mat ι) (hM : M.PosDef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian) :
    centralGap M X 1 ≤ geometric M X * Real.log 2 := by
  exact (central_gap_endpoint M X hM hp hn hX).trans
    (mul_le_mul_of_nonneg_right (hessian_le_geometric M X hM hX) (Real.log_nonneg (by norm_num)))

lemma shifted_gap_continuous (M X : Mat ι) (hM : M.IsHermitian) (hX : X.IsHermitian) :
    Continuous (fun r : ℝ => centralGap (shiftedMatrix M r) X 1) := by
  have hline (t : ℝ) : Continuous (fun r : ℝ => entropyLine (shiftedMatrix M r) X t) := by
    have hbase : (M+t • X).IsHermitian := hM.add (hX.smul (k:=t) (by rfl))
    have h := entropyLine_continuous (M+t • X) (1 : Mat ι) hbase Matrix.isHermitian_one
    have he : ∀ r : ℝ, entropyLine (shiftedMatrix M r) X t =
        entropyLine (M+t • X) 1 r := by
      intro r
      unfold entropyLine shiftedMatrix
      rw [add_right_comm M (r • 1) (t • X)]
    exact h.congr (fun r => (he r).symm)
  unfold centralGap
  exact (((hline 1).add (hline (-1))).div_const 2).sub (hline 0)

theorem central_gap_all (M X : Mat ι) (hM : M.PosSemidef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian) :
    centralGap M X 1 ≤ geometric M X * Real.log 2 := by
  have hcont := shifted_gap_continuous M X hM.isHermitian hX
  have hclosed : IsClosed {r : ℝ | centralGap (shiftedMatrix M r) X 1 ≤ geometric M X*Real.log 2} :=
    isClosed_le hcont continuous_const
  have hh : Ioi (0:ℝ) ⊆ {r : ℝ | centralGap (shiftedMatrix M r) X 1 ≤ geometric M X*Real.log 2} := by
    intro r hr
    have hpos := shifted_pos M hM r hr
    have hP : (shiftedMatrix M r+X).PosSemidef := by
      unfold shiftedMatrix
      rw [add_right_comm]
      exact hp.add (Matrix.PosSemidef.one.smul hr.le)
    have hN : (shiftedMatrix M r-X).PosSemidef := by
      unfold shiftedMatrix
      rw [add_sub_right_comm]
      exact hn.add (Matrix.PosSemidef.one.smul hr.le)
    exact (gap_positive_mean _ _ hpos hP hN hX).trans
      (mul_le_mul_of_nonneg_right (shifted_geometric_le M X hM hp hn hX r hr)
        (Real.log_nonneg (by norm_num)))
  have hz : (0:ℝ)∈closure (Ioi (0:ℝ)) := by
    rw [closure_Ioi]
    exact mem_Ici.mpr (le_refl (0:ℝ))
  have he := hclosed.closure_subset_iff.mpr hh hz
  change centralGap (shiftedMatrix M 0) X 1 ≤ geometric M X*Real.log 2 at he
  simpa [shiftedMatrix] using he

end LiuBound
