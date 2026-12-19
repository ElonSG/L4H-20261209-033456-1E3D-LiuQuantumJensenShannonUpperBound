import SpectralDifference
import LogDividedDifference

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def integrateEntries (a b : ℝ) (F : ℝ → Mat ι) : Mat ι :=
  Matrix.of fun i j => ∫ t in a..b, F t i j

omit [DecidableEq ι] in
lemma integrateEntries_mul_left (a b : ℝ) (U : Mat ι) (F : ℝ → Mat ι)
    (hF : ∀ i j, IntervalIntegrable (fun t => F t i j) volume a b) :
    integrateEntries a b (fun t => U*F t) = U*integrateEntries a b F := by
  ext i j
  simp only [integrateEntries,Matrix.of_apply,Matrix.mul_apply]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul]
  · intro k _
    exact (hF k j).const_mul _

omit [DecidableEq ι] in
lemma integrateEntries_mul_right (a b : ℝ) (V : Mat ι) (F : ℝ → Mat ι)
    (hF : ∀ i j, IntervalIntegrable (fun t => F t i j) volume a b) :
    integrateEntries a b (fun t => F t*V) = integrateEntries a b F*V := by
  ext i j
  simp only [integrateEntries,Matrix.of_apply,Matrix.mul_apply]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_mul_const]
  · intro k _
    exact (hF i k).mul_const _

omit [Fintype ι] [DecidableEq ι] in
lemma integrateEntries_congr (a b : ℝ) (F G : ℝ → Mat ι)
    (h : ∀ t ∈ Set.uIcc a b, F t=G t) :
    integrateEntries a b F=integrateEntries a b G := by
  ext i j
  simp only [integrateEntries,Matrix.of_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg (fun M : Mat ι => M i j) (h t ht)

omit [DecidableEq ι] in
lemma integral_conjugated (a b : ℝ) (U V : Mat ι) (F : ℝ → Mat ι)
    (hF : ∀ i j, IntervalIntegrable (fun t => F t i j) volume a b) :
    integrateEntries a b (fun t => U*F t*V) = U*integrateEntries a b F*V := by
  have hL (i j : ι) : IntervalIntegrable (fun t => (U*F t) i j) volume a b := by
    simp only [Matrix.mul_apply]
    have hs := IntervalIntegrable.sum (f := fun k t => U i k * F t k j) Finset.univ
        (fun k _ => (hF k j).const_mul (U i k))
    have he : (∑ k : ι, fun t => U i k * F t k j) =
        (fun t => ∑ k : ι, U i k * F t k j) := by
      funext t
      simp
    rw [he] at hs
    exact hs
  rw [integrateEntries_mul_right a b V (fun t => U*F t) hL,integrateEntries_mul_left a b U F hF]

end LiuBound
