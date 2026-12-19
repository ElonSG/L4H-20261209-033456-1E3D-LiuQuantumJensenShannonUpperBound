import GeometricTrace

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def shiftedMatrix (A : Mat ι) (r : ℝ) : Mat ι :=
  A+r • (1 : Mat ι)

omit [Fintype ι] in
lemma shifted_pos (A : Mat ι) (hA : A.PosSemidef) (r : ℝ) (hr : 0<r) :
    (shiftedMatrix A r).PosDef := by
  unfold shiftedMatrix
  exact (Matrix.PosDef.one.smul hr).posSemidef_add hA

lemma shifted_as_cfc (A : Mat ι) (hA : A.IsHermitian) (r : ℝ) :
    shiftedMatrix A r = cfc (fun x : ℝ => x+r) A := by
  unfold shiftedMatrix
  have hc : (spectrum ℝ A).Finite := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  change A+r • (1 : Mat ι) = cfc (fun x : ℝ => id x+r) A
  rw [cfc_add A id (fun _ => r) (hc.continuousOn _) (hc.continuousOn _),
    cfc_id ℝ (a:=A) hA.isSelfAdjoint,cfc_const r A hA.isSelfAdjoint,Algebra.algebraMap_eq_smul_one]

lemma shifted_invSqrt (A : Mat ι) (hA : A.IsHermitian) (r : ℝ) :
    invSqrt (shiftedMatrix A r) = cfc (fun x : ℝ => (x+r)^(-(1/2:ℝ))) A := by
  unfold invSqrt
  rw [shifted_as_cfc A hA r]
  have hc : (spectrum ℝ A).Finite := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  exact (cfc_comp (fun x : ℝ => x^(-(1/2:ℝ))) (fun x => x+r) A hA.isSelfAdjoint
    ((hc.image (fun x : ℝ => x+r)).continuousOn (fun x : ℝ => x^(-(1/2:ℝ)))) (hc.continuousOn _)).symm

lemma trace_shifted_geometry (A X : Mat ι) (hA : A.IsHermitian) (hX : X.IsHermitian) (r : ℝ) :
    let U := spectralU hA
    let a := hA.eigenvalues
    geometric (shiftedMatrix A r) X =
      ∑ i, ∑ j, Complex.normSq (basisChange U U X i j) *
      (a i+r)^(-(1/2:ℝ))*(a j+r)^(-(1/2:ℝ)) := by
  dsimp only
  let U := spectralU hA
  let Y := basisChange U U X
  let c := fun i => (hA.eigenvalues i+r)^(-(1/2:ℝ))
  let D := diagonal (fun i => (c i:ℂ))
  have hU : U.conjTranspose*U=1 := spectralU_left hA
  have hUR : U*U.conjTranspose=1 := spectralU_right hA
  have hS : invSqrt (shiftedMatrix A r)=U*D*U.conjTranspose := by
    rw [shifted_invSqrt A hA r]
    exact spectralU_cfc hA (fun x : ℝ => (x+r)^(-(1/2:ℝ)))
  have hX' : X=U*Y*U.conjTranspose := (basis_change_inverse U U X hUR hUR).symm
  unfold geometric
  conv_lhs => rw [hS,hX']
  have he : (U*Y*U.conjTranspose)*(U*D*U.conjTranspose)*
      (U*Y*U.conjTranspose)*(U*D*U.conjTranspose) =
      U*(Y*D*Y*D)*U.conjTranspose := by
    simp only [Matrix.mul_assoc]
    repeat rw [←Matrix.mul_assoc U.conjTranspose U,hU,Matrix.one_mul]
  rw [he,Matrix.trace_mul_cycle,hU,Matrix.one_mul]
  exact trace_diagonal_weight Y (basisChange_conj U X hX) c

end LiuBound
