import Superoperator

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def basisChange (U V X : Mat ι) : Mat ι :=
  U.conjTranspose * X * V

lemma basis_change_inverse (U V X : Mat ι)
    (hU : U*U.conjTranspose=1) (hV : V*V.conjTranspose=1) :
    U * basisChange U V X * V.conjTranspose = X := by
  simp only [basisChange,Matrix.mul_assoc]
  rw [hV,Matrix.mul_one,←Matrix.mul_assoc U U.conjTranspose X,hU,Matrix.one_mul]

lemma basis_change_left (U V X : Mat ι) (e : ι → ℝ)
    (hU : U.conjTranspose*U=1) (i j : ι) :
    basisChange U V ((U * diagonal (fun i => (e i : ℂ)) * U.conjTranspose)*X) i j =
      (e i : ℂ)*basisChange U V X i j := by
  unfold basisChange
  have he : U.conjTranspose*(U*diagonal (fun i => (e i : ℂ))*U.conjTranspose*X)*V =
      diagonal (fun i => (e i : ℂ))*(U.conjTranspose*X*V) := by
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc U.conjTranspose U,hU,Matrix.one_mul]
  rw [he,Matrix.diagonal_mul]

lemma basis_change_right (U V X : Mat ι) (f : ι → ℝ)
    (hV : V.conjTranspose*V=1) (i j : ι) :
    basisChange U V (X*(V * diagonal (fun j => (f j : ℂ)) * V.conjTranspose)) i j =
      basisChange U V X i j * (f j : ℂ) := by
  unfold basisChange
  have hf : U.conjTranspose*(X*(V*diagonal (fun j => (f j : ℂ))*V.conjTranspose))*V =
      (U.conjTranspose*X*V)*diagonal (fun j => (f j : ℂ)) := by
    simp only [Matrix.mul_assoc]
    rw [hV,Matrix.mul_one]
  rw [hf,Matrix.mul_diagonal]

noncomputable def unflatten (v : ι × ι → ℂ) : Mat ι :=
  Matrix.of fun i j => v (i,j)

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma flatten_unflatten (v : ι × ι → ℂ) : flatten (unflatten v)=v := rfl

noncomputable def solveMix (u : ℝ) (A B X : Mat ι) : Mat ι :=
  unflatten ((superMix u A B)⁻¹.mulVec (flatten X))

lemma solveMix_eq (u : ℝ) (A B X : Mat ι) (h : (superMix u A B).PosDef) :
    (u : ℂ) • (A*solveMix u A B X) + ((1-u : ℝ) : ℂ) • (solveMix u A B X*B) = X := by
  apply flatten_inj
  rw [← mix_action,solveMix,flatten_unflatten,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),Matrix.one_mulVec]

theorem solveMix_entry (u : ℝ) (A B X U V : Mat ι) (e f : ι → ℝ)
    (ha : A=U*diagonal (fun i => (e i : ℂ))*U.conjTranspose)
    (hb : B=V*diagonal (fun j => (f j : ℂ))*V.conjTranspose)
    (hU : U.conjTranspose*U=1) (hV : V.conjTranspose*V=1)
    (h : (superMix u A B).PosDef) (i j : ι)
    (hd : u*e i+(1-u)*f j≠0) :
    basisChange U V (solveMix u A B X) i j =
      basisChange U V X i j / ((u*e i+(1-u)*f j : ℝ) : ℂ) := by
  have hh := congrArg (fun Y => basisChange U V Y i j) (solveMix_eq u A B X h)
  have h1 : basisChange U V (A*solveMix u A B X) i j =
      (e i : ℂ)*basisChange U V (solveMix u A B X) i j := by
    have hl := basis_change_left U V (solveMix u A B X) e hU i j
    rw [←ha] at hl
    exact hl
  have h2 : basisChange U V (solveMix u A B X*B) i j =
      basisChange U V (solveMix u A B X) i j*(f j : ℂ) := by
    have hr := basis_change_right U V (solveMix u A B X) f hV i j
    rw [←hb] at hr
    exact hr
  have h3 : ∀ (r s : ℂ) (Y Z : Mat ι),
      basisChange U V (r • Y+s • Z) i j =
      r*basisChange U V Y i j+s*basisChange U V Z i j := by
    intro r s Y Z
    simp [basisChange,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  change basisChange U V ((u : ℂ) • (A*solveMix u A B X) + ((1-u : ℝ) : ℂ) • (solveMix u A B X*B)) i j = basisChange U V X i j at hh
  rw [h3,h1,h2] at hh
  apply (eq_div_iff (by exact_mod_cast hd)).mpr
  rw [←hh]
  push_cast
  ring

end LiuBound
