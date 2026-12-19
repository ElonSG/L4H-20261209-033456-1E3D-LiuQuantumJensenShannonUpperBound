import TraceDerivative

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def tracePair (X Y : Mat ι) : ℝ := (Matrix.trace (X*Y)).re

noncomputable def entropyLine (M X : Mat ι) (t : ℝ) : ℝ :=
  tracePair (M+t • X) (cfc Real.log (M+t • X))

noncomputable def entropyGradient (M X : Mat ι) (t : ℝ) : ℝ :=
  tracePair X (cfc Real.log (M+t • X)) + (Matrix.trace X).re

noncomputable def entropyHessian (M X : Mat ι) (t : ℝ) : ℝ :=
  tracePair X (integratedMix (M+t • X) (M+t • X) X)

lemma realPart_derivative {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun r => (f r).re) f'.re t := by
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h)

theorem entropyLine_derivative (M X : Mat ι) (s : Set ℝ) (hs : IsOpen s)
    (hp : ∀ t ∈ s, (M+t • X).PosDef) (t : ℝ) (ht : t∈s) :
    HasDerivAt (entropyLine M X) (entropyGradient M X t) t := by
  exact realPart_derivative (trace_entropy_derivative M X s hs hp t ht)

theorem entropyGradient_derivative (M X : Mat ι) (s : Set ℝ) (hs : IsOpen s)
    (hp : ∀ t ∈ s, (M+t • X).PosDef) (t : ℝ) (ht : t∈s) :
    HasDerivAt (entropyGradient M X) (entropyHessian M X t) t := by
  let A := M+t • X
  let D := integratedMix A A X
  have h (i j : ι) : HasDerivAt
      (fun r : ℝ => X i j*cfc Real.log (M+r • X) j i)
      (X i j*D j i) t :=
    (log_entry_hasDerivAt M X s hs hp t ht j i).const_mul (X i j)
  have htrace : HasDerivAt
      (fun r : ℝ => ∑ i, ∑ j, X i j*cfc Real.log (M+r • X) j i)
      (∑ i, ∑ j, X i j*D j i) t :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => h i j))
  have ht' : HasDerivAt (fun r : ℝ => Matrix.trace (X*cfc Real.log (M+r • X)))
      (Matrix.trace (X*D)) t := by
    simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply] using htrace
  exact (realPart_derivative ht').add_const (Matrix.trace X).re

end LiuBound
