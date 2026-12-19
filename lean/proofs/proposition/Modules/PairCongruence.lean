import PairedMatrix

open scoped ComplexOrder MatrixOrder
open Matrix Set

namespace LiuBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma matrix_congruence_mono (S A B : Matrix ι ι ℂ) (h : A ≤ B) :
    S.conjTranspose*A*S ≤ S.conjTranspose*B*S := by
  rw [Matrix.le_iff]
  have hh := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same S
  simpa only [mul_sub,sub_mul] using hh

lemma spectrum_abs_le (C : Matrix ι ι ℂ) (hC : C.IsHermitian)
    (hl : -1 ≤ C) (hu : C ≤ 1) :
    ∀ c ∈ spectrum ℝ C, |c| ≤ 1 := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ C) :=
    (by rw [hC.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _ :
      (spectrum ℝ C).Finite).continuousOn _
  have hl' := (cfc_le_iff (fun _ : ℝ => -1) id C (hc _) (hc _) hC.isSelfAdjoint).mp (by
    rw [cfc_const (-1) C hC.isSelfAdjoint,cfc_id ℝ (a := C) hC.isSelfAdjoint,map_neg,map_one]
    exact hl)
  have hu' := (cfc_le_iff id (fun _ : ℝ => 1) C (hc _) (hc _) hC.isSelfAdjoint).mp (by
    rw [cfc_id ℝ (a := C) hC.isSelfAdjoint,cfc_const 1 C hC.isSelfAdjoint,map_one]
    exact hu)
  exact fun c hc => abs_le.mpr ⟨hl' c hc,hu' c hc⟩

theorem paired_congruence_bound (T R : Matrix ι ι ℂ) (hT : T.PosDef)
    (hl : -T ≤ R) (hu : R ≤ T) (t : ℝ) (ht : 0≤t) (ht' : t<1) :
    (1/2 : ℝ) • ((T+t • R)⁻¹ + (T-t • R)⁻¹) ≤ (1-t^2)⁻¹ • T⁻¹ := by
  classical
  let S := CFC.sqrt T
  have hSnonneg : 0 ≤ S := CFC.sqrt_nonneg T
  have hS : S*S = T := CFC.sqrt_mul_sqrt_self T
  have hSu : IsUnit S := by
    have h := hT.isUnit
    rw [←hS] at h
    exact isUnit_of_mul_isUnit_left h
  have hSi : IsUnit S⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact isUnit_ringInverse.mpr hSu
  have hin : S⁻¹*S = 1 := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hSu)
  have hni : S*S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hSu)
  have hSH : S.conjTranspose = S := hSnonneg.posSemidef.isHermitian
  have hSiH : (S⁻¹).conjTranspose = S⁻¹ := hSnonneg.posSemidef.inv.isHermitian
  let C := S⁻¹*R*S⁻¹
  have hnorm : S⁻¹*T*S⁻¹ = 1 := by
    rw [←hS,←mul_assoc,hin,one_mul,hni]
  have hCupper : C ≤ 1 := by
    have h := matrix_congruence_mono S⁻¹ R T hu
    simpa only [hSiH,hnorm] using h
  have hClower : -1 ≤ C := by
    have h := matrix_congruence_mono S⁻¹ (-T) R hl
    simpa only [hSiH,mul_neg,neg_mul,hnorm] using h
  have hRH : R.conjTranspose = R := by
    have h := (Matrix.le_iff.mp hu).isHermitian
    change (T-R).conjTranspose = T-R at h
    rw [Matrix.conjTranspose_sub,hT.isHermitian.eq] at h
    exact (sub_right_inj (a:=T)).mp h
  have hCH : C.IsHermitian := by
    change (S⁻¹*R*S⁻¹).conjTranspose = _
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hSiH,hRH]
    simp [C,Matrix.mul_assoc]
  have hspec := spectrum_abs_le C hCH hClower hCupper
  have hpair := paired_matrix_bound C hCH hspec t ht ht'
  have hleft : S*(1+t • C)*S = T+t • R := by
    simp only [mul_add,add_mul,Matrix.mul_one,hS,Matrix.mul_smul,Matrix.smul_mul,C]
    congr 1
    rw [←mul_assoc,←mul_assoc,hni,one_mul,mul_assoc,hin,mul_one]
  have hright : S*(1-t • C)*S = T-t • R := by
    simp only [mul_sub,sub_mul,Matrix.mul_one,hS,Matrix.mul_smul,Matrix.smul_mul,C]
    congr 1
    rw [←mul_assoc,←mul_assoc,hni,one_mul,mul_assoc,hin,mul_one]
  have hfinal := matrix_congruence_mono S⁻¹ _ _ hpair
  simp only [hSiH,←Matrix.nonsing_inv_eq_ringInverse,Matrix.mul_smul,Matrix.smul_mul,
    mul_add,add_mul,Algebra.algebraMap_eq_smul_one,Matrix.mul_one] at hfinal
  have hp (D : Matrix ι ι ℂ) : S⁻¹*D⁻¹*S⁻¹ = (S*D*S)⁻¹ := by
    simp only [Matrix.mul_inv_rev,Matrix.mul_assoc]
  rw [hp (1+t • C),hp (1-t • C),hleft,hright,←Matrix.mul_inv_rev,hS] at hfinal
  exact hfinal

end LiuBound
