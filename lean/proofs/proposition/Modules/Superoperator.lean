import PairCongruence
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set

namespace LiuBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℂ

noncomputable def superLeft (A : Mat ι) : Mat (ι × ι) :=
  A ⊗ₖ (1 : Mat ι)

noncomputable def superRight (B : Mat ι) : Mat (ι × ι) :=
  (1 : Mat ι) ⊗ₖ B.transpose

noncomputable def superMix (u : ℝ) (A B : Mat ι) : Mat (ι × ι) :=
  u • superLeft A + (1-u) • superRight B

def flatten (X : Mat ι) : ι × ι → ℂ := fun p => X p.1 p.2

omit [Fintype ι] [DecidableEq ι] in
lemma flatten_inj : Function.Injective (flatten (ι := ι)) := by
  intro X Y h
  ext i j
  exact congrFun h (i,j)

lemma left_action (A X : Mat ι) :
    (superLeft A).mulVec (flatten X) = flatten (A*X) := by
  ext p
  rcases p with ⟨i,j⟩
  simp [superLeft,flatten, Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.mul_apply]

lemma right_action (B X : Mat ι) :
    (superRight B).mulVec (flatten X) = flatten (X*B) := by
  ext p
  rcases p with ⟨i,j⟩
  simp [superRight,flatten, Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.mul_apply,mul_comm]

lemma mix_action (u : ℝ) (A B X : Mat ι) :
    (superMix u A B).mulVec (flatten X) = flatten (((u : ℂ) • (A*X)) +
      (((1-u : ℝ) : ℂ) • (X*B))) := by
  rw [superMix,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,left_action,right_action]
  rfl

lemma left_psd {A : Mat ι} (h : A.PosSemidef) :
    (superLeft A).PosSemidef :=
  h.kronecker Matrix.PosSemidef.one

lemma right_psd {B : Mat ι} (h : B.PosSemidef) :
    (superRight B).PosSemidef :=
  Matrix.PosSemidef.one.kronecker h.transpose

lemma left_pos {A : Mat ι} (h : A.PosDef) :
    (superLeft A).PosDef :=
  h.kronecker Matrix.PosDef.one

lemma right_pos {B : Mat ι} (h : B.PosDef) :
    (superRight B).PosDef :=
  Matrix.PosDef.one.kronecker h.transpose

omit [Fintype ι] in
lemma left_sub (A B : Mat ι) : superLeft (A-B) = superLeft A-superLeft B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [superLeft,Matrix.kroneckerMap_apply,sub_mul]

omit [Fintype ι] in
lemma right_sub (A B : Mat ι) : superRight (A-B) = superRight A-superRight B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [superRight,Matrix.kroneckerMap_apply,mul_sub]

omit [Fintype ι] in
lemma mix_sub (u : ℝ) (A B C D : Mat ι) :
    superMix u (A-C) (B-D) = superMix u A B - superMix u C D := by
  simp only [superMix,left_sub,right_sub,smul_sub]
  abel

lemma mix_psd (u : ℝ) (hu : 0≤u) (hu' : u≤1) {A B : Mat ι}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (superMix u A B).PosSemidef := by
  unfold superMix
  exact ((left_psd hA).smul hu).add ((right_psd hB).smul (sub_nonneg.mpr hu'))

lemma mix_pos (u : ℝ) (hu : 0≤u) (hu' : u≤1) {A B : Mat ι}
    (hA : A.PosDef) (hB : B.PosDef) :
    (superMix u A B).PosDef := by
  by_cases h0 : u=0
  · subst u
    simpa [superMix] using right_pos hB
  unfold superMix
  exact ((left_pos hA).smul (lt_of_le_of_ne hu (Ne.symm h0))).add_posSemidef
    ((right_psd hB.posSemidef).smul (sub_nonneg.mpr hu'))

omit [Fintype ι] in
lemma left_add (A B : Mat ι) : superLeft (A+B) = superLeft A+superLeft B := by
  simp [superLeft,Matrix.add_kronecker]

omit [Fintype ι] in
lemma right_add (A B : Mat ι) : superRight (A+B) = superRight A+superRight B := by
  simp [superRight,Matrix.kronecker_add]

omit [Fintype ι] in
lemma left_smul (t : ℝ) (A : Mat ι) : superLeft (t • A) = t • superLeft A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [superLeft,Matrix.kroneckerMap_apply,mul_assoc]

omit [Fintype ι] in
lemma right_smul (t : ℝ) (B : Mat ι) : superRight (t • B) = t • superRight B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [superRight,Matrix.kroneckerMap_apply,mul_left_comm]

omit [Fintype ι] in
lemma mix_add (u : ℝ) (A B C D : Mat ι) :
    superMix u (A+C) (B+D) = superMix u A B + superMix u C D := by
  simp only [superMix,left_add,right_add,smul_add]
  abel

omit [Fintype ι] in
lemma mix_smul (u t : ℝ) (A B : Mat ι) :
    superMix u (t • A) (t • B) = t • superMix u A B := by
  simp only [superMix,left_smul,right_smul,smul_add,smul_smul]
  rw [mul_comm u t,mul_comm (1-u) t]

theorem paired_mix_bound (M X : Mat ι) (hM : M.PosDef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef)
    (u t : ℝ) (hu : 0≤u) (hu' : u≤1) (ht : 0≤t) (ht' : t<1) :
    (1/2 : ℝ) • ((superMix u (M+t • X) (M+t • X))⁻¹ +
      (superMix u (M-t • X) (M-t • X))⁻¹) ≤ (1-t^2)⁻¹ • (superMix u M M)⁻¹ := by
  rw [mix_add,mix_sub,mix_smul]
  apply paired_congruence_bound _ _ (mix_pos u hu hu' hM hM) _ _ t ht ht'
  · rw [Matrix.le_iff,sub_neg_eq_add,add_comm,← mix_add]
    exact mix_psd u hu hu' hp hp
  · rw [Matrix.le_iff,← mix_sub]
    exact mix_psd u hu hu' hn hn

end LiuBound
