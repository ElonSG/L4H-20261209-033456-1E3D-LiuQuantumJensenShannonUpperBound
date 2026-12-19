import GeometricTrace

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma psd_zero_column (A : Mat ι) (hA : A.PosSemidef) (i : ι) (hi : A i i=0) :
    ∀ j, A j i=0 := by
  let x : ι → ℂ := Pi.single i 1
  have hzero : star x ⬝ᵥ A.mulVec x=0 := by
    simp [x,Matrix.mulVec,dotProduct,Pi.single_apply,hi]
  have hmul := hA.dotProduct_mulVec_zero_iff.mp hzero
  intro j
  have h := congrFun hmul j
  simpa [x,Matrix.mulVec,dotProduct,Pi.single_apply] using h

lemma spectral_kernel_zero (M X : Mat ι) (hM : M.PosSemidef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian) :
    let U := spectralU hM.isHermitian
    let a := hM.isHermitian.eigenvalues
    ∀ i j, a i=0 ∨ a j=0 → basisChange U U X i j=0 := by
  dsimp only
  let U := spectralU hM.isHermitian
  let Y := basisChange U U X
  let a := hM.isHermitian.eigenvalues
  let D := diagonal (fun i => (a i:ℂ))
  have hU : U.conjTranspose*U=1 := spectralU_left hM.isHermitian
  have hD : basisChange U U M=D := by
    unfold basisChange
    conv_lhs => rw [spectralU_diagonal hM.isHermitian]
    change U.conjTranspose*(U*D*U.conjTranspose)*U=D
    simp only [Matrix.mul_assoc]
    rw [hU,Matrix.mul_one,←Matrix.mul_assoc U.conjTranspose U,hU,Matrix.one_mul]
  have hP : (D+Y).PosSemidef := by
    have hh := hp.conjTranspose_mul_mul_same U
    change (U.conjTranspose*(M+X)*U).PosSemidef at hh
    simp only [mul_add,add_mul] at hh
    change (basisChange U U M+Y).PosSemidef at hh
    rwa [hD] at hh
  have hN : (D-Y).PosSemidef := by
    have hh := hn.conjTranspose_mul_mul_same U
    change (U.conjTranspose*(M-X)*U).PosSemidef at hh
    simp only [mul_sub,sub_mul] at hh
    change (basisChange U U M-Y).PosSemidef at hh
    rwa [hD] at hh
  have hz (i : ι) (hi : a i=0) (j : ι) : Y j i=0 := by
    have hd : D i i=0 := by simp [D,hi]
    have h₁ : 0≤Y i i := by
      have h := hP.diag_nonneg (i:=i)
      simpa only [Matrix.add_apply,hd,zero_add] using h
    have h₂ : 0≤-Y i i := by
      have h := hN.diag_nonneg (i:=i)
      simpa only [Matrix.sub_apply,hd,zero_sub] using h
    have hdiag : Y i i=0 := le_antisymm (neg_nonneg.mp h₂) h₁
    have hcol := psd_zero_column (D+Y) hP i (by simp [hd,hdiag]) j
    have hdcol : D j i=0 := by
      by_cases h : j=i
      · subst j
        exact hd
      · simp [D,Matrix.diagonal_apply,h]
    simpa only [Matrix.add_apply,hdcol,zero_add] using hcol
  intro i j hij
  change Y i j=0
  rcases hij with hi|hj
  · have hY := basisChange_conj U X hX
    have hh := (hY.apply i j)
    change star (Y j i)=Y i j at hh
    rw [hz i hi j,star_zero] at hh
    exact hh.symm
  · exact hz j hj i

end LiuBound
