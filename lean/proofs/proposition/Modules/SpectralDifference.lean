import ModeFormula
import Mathlib.Analysis.Matrix.PosDef

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cfc_spectral_difference (A B U V : Mat ι) (e f : ι → ℝ)
    (hU : U.conjTranspose*U=1) (hV : V.conjTranspose*V=1)
    (ha : A=U*diagonal (fun i => (e i : ℂ))*U.conjTranspose)
    (hb : B=V*diagonal (fun j => (f j : ℂ))*V.conjTranspose)
    (i j : ι) :
    basisChange U V (A-B) i j =
      ((e i-f j : ℝ) : ℂ)*(U.conjTranspose*V) i j := by
  have h1 : U.conjTranspose*A*V = diagonal (fun i => (e i : ℂ))*(U.conjTranspose*V) := by
    rw [ha]
    simp only [←Matrix.mul_assoc,hU,Matrix.one_mul]
  have h2 : U.conjTranspose*B*V = (U.conjTranspose*V)*diagonal (fun j => (f j : ℂ)) := by
    rw [hb]
    simp only [Matrix.mul_assoc,hV,Matrix.mul_one]
  rw [basisChange,mul_sub,sub_mul,h1,h2,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  push_cast
  ring

noncomputable def spectralU {A : Mat ι} (hA : A.IsHermitian) : Mat ι :=
  hA.eigenvectorUnitary

lemma spectralU_left {A : Mat ι} (hA : A.IsHermitian) :
    (spectralU hA).conjTranspose * spectralU hA = 1 := by
  exact Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.property

lemma spectralU_right {A : Mat ι} (hA : A.IsHermitian) :
    spectralU hA * (spectralU hA).conjTranspose = 1 := by
  exact Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property

lemma spectralU_diagonal {A : Mat ι} (hA : A.IsHermitian) :
    A = spectralU hA * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (spectralU hA).conjTranspose := by
  exact hA.spectral_theorem

lemma spectralU_cfc {A : Mat ι} (hA : A.IsHermitian) (g : ℝ → ℝ) :
    cfc g A = spectralU hA * diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * (spectralU hA).conjTranspose := by
  rw [hA.cfc_eq]
  rfl

theorem solveMix_difference (A B : Mat ι) (hA : A.PosDef) (hB : B.PosDef)
    (u : ℝ) (hu : 0≤u) (hu' : u≤1) (i j : ι) :
    let U := spectralU hA.isHermitian
    let V := spectralU hB.isHermitian
    let a := hA.isHermitian.eigenvalues i
    let b := hB.isHermitian.eigenvalues j
    basisChange U V (solveMix u A B (A-B)) i j =
      (((a-b)/(u*a+(1-u)*b) : ℝ) : ℂ)*(U.conjTranspose*V) i j := by
  dsimp only
  rw [solveMix_entry u A B (A-B) _ _ _ _ (spectralU_diagonal hA.isHermitian)
    (spectralU_diagonal hB.isHermitian) (spectralU_left hA.isHermitian)
    (spectralU_left hB.isHermitian) (mix_pos u hu hu' hA hB)]
  · rw [cfc_spectral_difference A B _ _ _ _ (spectralU_left hA.isHermitian)
      (spectralU_left hB.isHermitian) (spectralU_diagonal hA.isHermitian)
      (spectralU_diagonal hB.isHermitian)]
    push_cast
    ring
  · have ha := hA.eigenvalues_pos i
    have hb := hB.eigenvalues_pos j
    rcases eq_or_lt_of_le hu with rfl|hu
    · simpa using hb.ne'
    · exact (add_pos_of_pos_of_nonneg (mul_pos hu ha)
        (mul_nonneg (sub_nonneg.mpr hu') hb.le)).ne'

end LiuBound
