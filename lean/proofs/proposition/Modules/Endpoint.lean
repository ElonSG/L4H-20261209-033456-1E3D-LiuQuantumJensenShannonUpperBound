import CentralGap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix Set Filter Topology

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma entropy_cfc (A : Mat ι) (hA : A.IsHermitian) :
    A*cfc Real.log A = cfc (fun x : ℝ => x*Real.log x) A := by
  have hc : (spectrum ℝ A).Finite := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  change A*cfc Real.log A = cfc (fun x : ℝ => id x*Real.log x) A
  rw [cfc_mul id Real.log A (hc.continuousOn _) (hc.continuousOn _),cfc_id ℝ (a:=A) hA.isSelfAdjoint]

lemma entropyLine_continuous (M X : Mat ι) (hM : M.IsHermitian) (hX : X.IsHermitian) :
    Continuous (entropyLine M X) := by
  have hp (t : ℝ) : (M+t • X).IsHermitian := by
    exact hM.add (hX.smul (k:=t) (by rfl))
  have hcont : Continuous (fun t : ℝ => M+t • X) := by fun_prop
  have hc := Continuous.cfc_of_mem_nhdsSet (A:=Mat ι) (s:=Set.univ)
    (fun x : ℝ => x*Real.log x) (Filter.univ_mem) hcont
    (fun t => (hp t).isSelfAdjoint) Real.continuous_mul_log.continuousOn
  have he : entropyLine M X = fun t : ℝ => (Matrix.trace
      (cfc (fun x : ℝ => x*Real.log x) (M+t • X))).re := by
    funext t
    simp only [entropyLine,tracePair,entropy_cfc _ (hp t)]
  rw [he]
  exact Complex.continuous_re.comp hc.matrix_trace

theorem central_gap_endpoint (M X : Mat ι) (hM : M.PosDef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian) :
    centralGap M X 1 ≤ entropyHessian M X 0 * Real.log 2 := by
  have hc : Continuous (centralGap M X) := by
    unfold centralGap
    have h := entropyLine_continuous M X hM.isHermitian hX
    exact ((h.add (h.comp continuous_neg)).div_const 2).sub continuous_const
  have hd : Continuous (fun t => entropyHessian M X 0 * binaryGap t) :=
    continuous_const.mul binaryGap_continuous
  have hclosed : IsClosed {t : ℝ | centralGap M X t ≤ entropyHessian M X 0 * binaryGap t} :=
    isClosed_le hc hd
  have hh : Ioo (0:ℝ) 1 ⊆ {t : ℝ | centralGap M X t ≤ entropyHessian M X 0 * binaryGap t} :=
    fun t ht => central_gap_bound M X hM hp hn hX t ht.1.le ht.2
  have h1 : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  have he := hclosed.closure_subset_iff.mpr hh h1
  change centralGap M X 1 ≤ entropyHessian M X 0*binaryGap 1 at he
  simpa only [binaryGap_one] using he

end LiuBound
