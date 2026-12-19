import ScalarGap

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def centralGap (M X : Mat ι) (t : ℝ) : ℝ :=
  (entropyLine M X t + entropyLine M X (-t))/2-entropyLine M X 0

noncomputable def centralGradient (M X : Mat ι) (t : ℝ) : ℝ :=
  (entropyGradient M X t-entropyGradient M X (-t))/2

lemma centralGap_zero (M X : Mat ι) : centralGap M X 0=0 := by
  simp [centralGap]

lemma centralGradient_zero (M X : Mat ι) : centralGradient M X 0=0 := by
  simp [centralGradient]

lemma centralGap_derivative (M X : Mat ι) (hM : M.PosDef) (hp : (M+X).PosSemidef)
    (hn : (M-X).PosSemidef) (t : ℝ) (ht : -1<t) (ht' : t<1) :
    HasDerivAt (centralGap M X) (centralGradient M X t) t := by
  let s := Ioo (-1:ℝ) 1
  have hpos (r : ℝ) (hr : r∈s) := line_pos M X hM hp hn r hr.1 hr.2
  have h₁ := entropyLine_derivative M X s isOpen_Ioo hpos t ⟨ht,ht'⟩
  have h₂ := entropyLine_derivative M X s isOpen_Ioo hpos (-t) ⟨by linarith,by linarith⟩
  have h := ((h₁.add (h₂.comp t (hasDerivAt_neg t))).div_const 2).sub_const (entropyLine M X 0)
  unfold centralGap centralGradient
  simpa only [Function.comp_def,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,mul_neg, mul_one,sub_eq_add_neg] using h

lemma centralGradient_derivative (M X : Mat ι) (hM : M.PosDef) (hp : (M+X).PosSemidef)
    (hn : (M-X).PosSemidef) (t : ℝ) (ht : -1<t) (ht' : t<1) :
    HasDerivAt (centralGradient M X) ((entropyHessian M X t+entropyHessian M X (-t))/2) t := by
  let s := Ioo (-1:ℝ) 1
  have hpos (r : ℝ) (hr : r∈s) := line_pos M X hM hp hn r hr.1 hr.2
  have h₁ := entropyGradient_derivative M X s isOpen_Ioo hpos t ⟨ht,ht'⟩
  have h₂ := entropyGradient_derivative M X s isOpen_Ioo hpos (-t) ⟨by linarith,by linarith⟩
  have h := (h₁.sub (h₂.comp t (hasDerivAt_neg t))).div_const 2
  unfold centralGradient
  simpa only [Function.comp_def,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,mul_neg,mul_one,sub_eq_add_neg,neg_neg] using h

lemma compare_on_Icc (f f' : ℝ → ℝ) (r : ℝ) (hr : 0≤r)
    (h : ∀ t∈Icc 0 r, HasDerivAt f (f' t) t)
    (h' : ∀ t∈Icc 0 r, 0≤f' t) :
    f 0≤f r := by
  have hm : MonotoneOn f (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
    · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(h t (interior_subset ht)).deriv]
      exact h' t (interior_subset ht)
  exact hm ⟨le_rfl,hr⟩ ⟨hr,le_rfl⟩ hr

theorem central_gap_bound (M X : Mat ι) (hM : M.PosDef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian)
    (r : ℝ) (hr : 0≤r) (hr' : r<1) :
    centralGap M X r ≤ entropyHessian M X 0 * binaryGap r := by
  let C := entropyHessian M X 0
  have hgradient (t : ℝ) (ht : 0≤t) (ht' : t<1) :
      centralGradient M X t ≤ C*binaryGradient t := by
    have h := compare_on_Icc (fun u => C*binaryGradient u-centralGradient M X u)
      (fun u => C*(1-u^2)⁻¹-(entropyHessian M X u+entropyHessian M X (-u))/2)
      t ht
      (fun u hu => ((binaryGradient_derivative u (by linarith [hu.1]) (lt_of_le_of_lt hu.2 ht')).const_mul C).sub
        (centralGradient_derivative M X hM hp hn u (by linarith [hu.1]) (lt_of_le_of_lt hu.2 ht')))
      (fun u hu => sub_nonneg.mpr (by
        simpa [C,mul_comm] using central_hessian_bound M X hM hp hn hX u hu.1 (lt_of_le_of_lt hu.2 ht')))
    simp only [binaryGradient_zero,centralGradient_zero,mul_zero,sub_zero] at h
    exact sub_nonneg.mp h
  have h := compare_on_Icc (fun u => C*binaryGap u-centralGap M X u)
    (fun u => C*binaryGradient u-centralGradient M X u) r hr
    (fun u hu => ((binaryGap_derivative u (by linarith [hu.1]) (lt_of_le_of_lt hu.2 hr')).const_mul C).sub
      (centralGap_derivative M X hM hp hn u (by linarith [hu.1]) (lt_of_le_of_lt hu.2 hr')))
    (fun u hu => sub_nonneg.mpr (hgradient u hu.1 (lt_of_le_of_lt hu.2 hr')))
  simp only [binaryGap_zero,centralGap_zero,mul_zero,sub_zero] at h
  exact sub_nonneg.mp h

end LiuBound
