import Target
import Normalize

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n ρ σ hρ hσ
  let M : LiuBound.Mat (Fin n) := (1/2:ℝ) • (ρ+σ)
  let X : LiuBound.Mat (Fin n) := (1/2:ℝ) • (ρ-σ)
  have hM : M.PosSemidef := (hρ.1.add hσ.1).smul (by norm_num)
  have hX : X.IsHermitian := (hρ.1.isHermitian.sub hσ.1.isHermitian).smul (k:=(1/2:ℝ)) (by rfl)
  have hplus : M+X=ρ := by
    dsimp [M,X]
    module
  have hminus : M-X=σ := by
    dsimp [M,X]
    module
  have hsum : (2:ℝ) • M=ρ+σ := by
    dsimp [M]
    rw [smul_smul]
    norm_num
  have hdiff : (2:ℝ) • X=ρ-σ := by
    dsimp [X]
    rw [smul_smul]
    norm_num
  have hmid : (1/2:ℂ) • (ρ+σ)=M := by
    change (1 / 2 : ℂ) • (ρ+σ) = (((1/2:ℝ):ℂ)) • (ρ+σ)
    push_cast
    rfl
  have hbound := LiuBound.central_gap_all M X hM (hplus.symm ▸ hρ.1) (hminus.symm ▸ hσ.1) hX
  have hQTD : liuQTD ρ σ = LiuBound.geometric M X := by
    unfold liuQTD
    change (1/2:ℝ) * (Matrix.trace ((ρ-σ)*LiuBound.invSqrt (ρ+σ)*(ρ-σ)*LiuBound.invSqrt (ρ+σ))).re = _
    rw [←hsum,←hdiff]
    exact LiuBound.geometric_twice M X hM
  have hQJS : liuQJS2 ρ σ = LiuBound.centralGap M X 1 / Real.log 2 := by
    unfold liuQJS2 LiuBound.centralGap LiuBound.entropyLine LiuBound.tracePair
    rw [hmid,LiuBound.vonNeumann_eq M hM.isHermitian,
      LiuBound.vonNeumann_eq ρ hρ.1.isHermitian,LiuBound.vonNeumann_eq σ hσ.1.isHermitian]
    simp only [one_smul,neg_smul,sub_eq_add_neg,zero_smul,add_zero]
    rw [hplus,←sub_eq_add_neg M X,hminus]
    ring
  rw [hQJS,hQTD]
  exact (div_le_iff₀ (Real.log_pos (by norm_num))).mpr hbound
