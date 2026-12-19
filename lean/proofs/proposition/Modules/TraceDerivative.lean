import LogDerivative
import Mathlib.Analysis.Complex.RealDeriv

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_solveMix (u : ℝ) (A X : Mat ι) (hA : A.PosDef) (hu : 0≤u) (hv : u≤1) :
    Matrix.trace (A*solveMix u A A X) = Matrix.trace X := by
  have h := congrArg Matrix.trace (solveMix_eq u A A X (mix_pos u hu hv hA hA))
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_mul_comm (solveMix u A A X) A] at h
  simp only [smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_one] at h
  calc
    Matrix.trace (A*solveMix u A A X) =
        (u : ℂ)*Matrix.trace (A*solveMix u A A X) +
          (1-(u : ℂ))*Matrix.trace (A*solveMix u A A X) := by ring
    _ = Matrix.trace X := h

lemma trace_integrateEntries (a b : ℝ) (F : ℝ → Mat ι)
    (hF : ∀ i, IntervalIntegrable (fun t => F t i i) volume a b) :
    Matrix.trace (integrateEntries a b F) = ∫ t in a..b, Matrix.trace (F t) := by
  simp only [Matrix.trace,Matrix.diag_apply,integrateEntries,Matrix.of_apply]
  rw [intervalIntegral.integral_finsetSum]
  exact fun i _ => hF i

lemma trace_integratedMix (A X : Mat ι) (hA : A.PosDef) :
    Matrix.trace (A*integratedMix A A X) = Matrix.trace X := by
  have hcont : ContinuousOn (fun u : ℝ => solveMix u A A X) (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_solveMix (Z:=Icc (0:ℝ) 1) Subtype.val (fun _ => A) (fun _ => A) (fun _ => X)
      continuous_subtype_val continuous_const continuous_const continuous_const (fun _ => hA)
      (fun _ => hA) (fun u => u.property.1) (fun u => u.property.2)
  have hentry (i j : ι) : IntervalIntegrable (fun u => solveMix u A A X i j) volume 0 1 := by
    have h : ContinuousOn (fun u => solveMix u A A X i j) (Icc 0 1) :=
      ((continuous_id.matrix_elem i j).continuousOn.comp hcont (mapsTo_univ _ _))
    exact h.intervalIntegrable_of_Icc zero_le_one
  change Matrix.trace (A*integrateEntries 0 1 (fun u => solveMix u A A X)) = _
  rw [←integrateEntries_mul_left 0 1 A _ hentry]
  have hprod : ContinuousOn (fun u : ℝ => A*solveMix u A A X) (Icc 0 1) :=
    continuousOn_const.mul hcont
  rw [trace_integrateEntries]
  · rw [intervalIntegral.integral_congr (g:=fun _ => Matrix.trace X)]
    · simp
    · intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      exact trace_solveMix u A X hA hu.1 hu.2
  · intro i
    have h : ContinuousOn (fun u => (A*solveMix u A A X) i i) (Icc 0 1) :=
      ((continuous_id.matrix_elem i i).continuousOn.comp hprod (mapsTo_univ _ _))
    exact h.intervalIntegrable_of_Icc zero_le_one

lemma line_entry_hasDerivAt (M X : Mat ι) (t : ℝ) (i j : ι) :
    HasDerivAt (fun r : ℝ => (M+r • X) i j) (X i j) t := by
  have h := (hasDerivAt_id t).ofReal_comp.mul_const (X i j)
  have h' := h.const_add (M i j)
  simpa using h'

theorem trace_entropy_derivative (M X : Mat ι) (s : Set ℝ) (hs : IsOpen s)
    (hp : ∀ t ∈ s, (M+t • X).PosDef) (t : ℝ) (ht : t∈s) :
    HasDerivAt (fun r : ℝ => Matrix.trace ((M+r • X)*cfc Real.log (M+r • X)))
      (Matrix.trace (X*cfc Real.log (M+t • X))+Matrix.trace X) t := by
  let A := M+t • X
  let D := integratedMix A A X
  have h (i j : ι) : HasDerivAt
      (fun r : ℝ => (M+r • X) i j*cfc Real.log (M+r • X) j i)
      (X i j*cfc Real.log A j i + A i j*D j i) t := by
    exact (line_entry_hasDerivAt M X t i j).mul (log_entry_hasDerivAt M X s hs hp t ht j i)
  have htrace : HasDerivAt
      (fun r : ℝ => ∑ i, ∑ j, (M+r • X) i j*cfc Real.log (M+r • X) j i)
      (∑ i, ∑ j, (X i j*cfc Real.log A j i + A i j*D j i)) t :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => h i j))
  have hsum : (∑ i, ∑ j, (X i j*cfc Real.log A j i + A i j*D j i)) =
      Matrix.trace (X*cfc Real.log A)+Matrix.trace X := by
    rw [←trace_integratedMix A X (hp t ht)]
    simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,D,Finset.sum_add_distrib]
  rw [hsum] at htrace
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,A] using htrace

end LiuBound
