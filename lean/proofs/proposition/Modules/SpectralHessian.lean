import CentralGap

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def hsPair (X Y : Mat ι) : ℝ :=
  (Matrix.trace (X.conjTranspose*Y)).re

lemma hsPair_basis (U V X Y : Mat ι)
    (hU : U*U.conjTranspose=1) (hV : V*V.conjTranspose=1) :
    hsPair (basisChange U V X) (basisChange U V Y)=hsPair X Y := by
  unfold hsPair basisChange
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have h : (V.conjTranspose * (X.conjTranspose * U)) *
      (U.conjTranspose * Y * V) = V.conjTranspose * (X.conjTranspose*Y) * V := by
    simp only [Matrix.mul_assoc]
    conv_lhs => rw [←Matrix.mul_assoc U U.conjTranspose (Y*V),hU,Matrix.one_mul]
  rw [h,Matrix.trace_mul_cycle,←Matrix.mul_assoc,hV,Matrix.one_mul]

omit [DecidableEq ι] in
lemma hsPair_entries (X Y : Mat ι) :
    hsPair X Y=∑ i, ∑ j, (star (X i j)*Y i j).re := by
  simp only [hsPair,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  exact Finset.sum_comm

theorem mix_spectral_pair (A X : Mat ι) (hA : A.PosDef) (hX : X.IsHermitian)
    (u : ℝ) (hu : 0≤u) (hv : u≤1) :
    let U := spectralU hA.isHermitian
    let a := hA.isHermitian.eigenvalues
    tracePair X (solveMix u A A X) =
      ∑ i, ∑ j, Complex.normSq (basisChange U U X i j)/(u*a i+(1-u)*a j) := by
  dsimp only
  let U := spectralU hA.isHermitian
  let a := hA.isHermitian.eigenvalues
  change tracePair X (solveMix u A A X) = _
  have he : tracePair X (solveMix u A A X)=hsPair X (solveMix u A A X) := by
    rw [tracePair,hsPair,hX.eq]
  rw [he,←hsPair_basis U U _ _ (spectralU_right hA.isHermitian)
    (spectralU_right hA.isHermitian),hsPair_entries]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hden := denom_pos (a i) (a j) (hA.eigenvalues_pos i) (hA.eigenvalues_pos j) u ⟨hu,hv⟩
  rw [solveMix_entry u A A X U U a a (spectralU_diagonal hA.isHermitian)
    (spectralU_diagonal hA.isHermitian) (spectralU_left hA.isHermitian)
    (spectralU_left hA.isHermitian) (mix_pos u hu hv hA hA) i j hden.ne']
  let z := basisChange U U X i j
  let c := u*a i+(1-u)*a j
  change (star z*(z/(c:ℂ))).re=Complex.normSq z/c
  have hz : star z*z=(Complex.normSq z:ℂ) := by
    rw [mul_comm]
    exact Complex.mul_conj z
  rw [div_eq_mul_inv,←mul_assoc,hz,←Complex.ofReal_inv,←Complex.ofReal_mul,Complex.ofReal_re,div_eq_mul_inv]

end LiuBound
