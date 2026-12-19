import Hessian

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def quadratic (v : ι → ℂ) (A : Mat ι) : ℝ :=
  (star v ⬝ᵥ A.mulVec v).re

lemma quadratic_mono (v : ι → ℂ) (A B : Mat ι) (h : A≤B) :
    quadratic v A ≤ quadratic v B := by
  have hp := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  have hh : 0 ≤ (star v ⬝ᵥ (B-A).mulVec v).re := by
    exact hp.1
  simp only [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re] at hh
  exact sub_nonneg.mp hh

lemma quadratic_add (v : ι → ℂ) (A B : Mat ι) :
    quadratic v (A+B)=quadratic v A+quadratic v B := by
  simp [quadratic,Matrix.add_mulVec,dotProduct_add]

lemma quadratic_scale (v : ι → ℂ) (r : ℝ) (A : Mat ι) :
    quadratic v (r • A)=r*quadratic v A := by
  simp [quadratic,Matrix.smul_mulVec,dotProduct_smul,Complex.real_smul]

lemma tracePair_solveMix (A B X : Mat ι) (hX : X.IsHermitian) (u : ℝ) :
    tracePair X (solveMix u A B X) = quadratic (flatten X) ((superMix u A B)⁻¹) := by
  unfold tracePair quadratic
  congr 1
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,
    flatten,solveMix,unflatten,Matrix.of_apply,Fintype.sum_prod_type,Pi.star_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [←hX.apply j i]

lemma tracePair_integratedMix (A B X : Mat ι) (hA : A.PosDef) (hB : B.PosDef) :
    tracePair X (integratedMix A B X) =
      ∫ u in (0:ℝ)..1, tracePair X (solveMix u A B X) := by
  have hcont : ContinuousOn (fun u : ℝ => solveMix u A B X) (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_solveMix (Z:=Icc (0:ℝ) 1) Subtype.val (fun _ => A) (fun _ => B) (fun _ => X)
      continuous_subtype_val continuous_const continuous_const continuous_const (fun _ => hA)
      (fun _ => hB) (fun u => u.property.1) (fun u => u.property.2)
  have hentry (i j : ι) : IntervalIntegrable (fun u => solveMix u A B X i j) volume 0 1 :=
    (((continuous_id.matrix_elem i j).continuousOn.comp hcont (mapsTo_univ _ _))).intervalIntegrable_of_Icc zero_le_one
  have hprod : ContinuousOn (fun u : ℝ => X*solveMix u A B X) (Icc 0 1) :=
    continuousOn_const.mul hcont
  have htrace : IntervalIntegrable (fun u => Matrix.trace (X*solveMix u A B X)) volume 0 1 :=
    (continuous_id.matrix_trace.continuousOn.comp hprod (mapsTo_univ _ _)).intervalIntegrable_of_Icc zero_le_one
  unfold tracePair integratedMix
  rw [←integrateEntries_mul_left 0 1 X _ hentry,trace_integrateEntries]
  · exact (Complex.reCLM.intervalIntegral_comp_comm htrace).symm
  · intro i
    exact ((continuous_id.matrix_elem i i).continuousOn.comp hprod (mapsTo_univ _ _)).intervalIntegrable_of_Icc zero_le_one

lemma paired_quadratic (M X : Mat ι) (hM : M.PosDef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian)
    (u t : ℝ) (hu : 0≤u) (hv : u≤1) (ht : 0≤t) (ht' : t<1) :
    (tracePair X (solveMix u (M+t • X) (M+t • X) X)+
      tracePair X (solveMix u (M-t • X) (M-t • X) X))/2 ≤
      (1-t^2)⁻¹ * tracePair X (solveMix u M M X) := by
  simp only [tracePair_solveMix _ _ X hX]
  have h := quadratic_mono (flatten X) _ _ (paired_mix_bound M X hM hp hn u t hu hv ht ht')
  rw [quadratic_scale,quadratic_add,quadratic_scale] at h
  linarith only [h]

end LiuBound
