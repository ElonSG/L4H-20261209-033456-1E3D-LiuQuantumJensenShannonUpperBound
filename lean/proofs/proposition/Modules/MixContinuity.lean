import LogMatrixIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma continuous_superLeft : Continuous (superLeft (ι:=ι)) := by
  apply continuous_matrix
  intro i j
  simp only [superLeft,Matrix.kroneckerMap_apply]
  fun_prop

omit [Fintype ι] in
lemma continuous_superRight : Continuous (superRight (ι:=ι)) := by
  apply continuous_matrix
  intro i j
  simp only [superRight,Matrix.kroneckerMap_apply,Matrix.transpose_apply]
  fun_prop

lemma continuous_superMix {Z : Type*} [TopologicalSpace Z]
    (u : Z → ℝ) (A B : Z → Mat ι)
    (hu : Continuous u) (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun z => superMix (u z) (A z) (B z)) := by
  unfold superMix
  exact (hu.smul (continuous_superLeft.comp hA)).add
    ((continuous_const.sub hu).smul (continuous_superRight.comp hB))

lemma continuous_matrix_inv_of_pos {Z : Type*} [TopologicalSpace Z]
    (A : Z → Mat ι) (hA : Continuous A) (hp : ∀ z, (A z).PosDef) :
    Continuous (fun z => (A z)⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hdet : (A z).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hp z).isUnit)
  have hi : ContinuousAt Ring.inverse (A z).det := by
    have he : (Ring.inverse : ℂ → ℂ) = Inv.inv := by
      funext x
      exact Ring.inverse_eq_inv x
    rw [he]
    exact continuousAt_inv₀ hdet
  exact (continuousAt_matrix_inv (A z) hi).comp hA.continuousAt

lemma continuous_solveMix {Z : Type*} [TopologicalSpace Z] (u : Z → ℝ)
    (A B X : Z → Mat ι) (hu : Continuous u) (hA : Continuous A) (hB : Continuous B)
    (hX : Continuous X) (hp : ∀ z, (A z).PosDef) (hq : ∀ z, (B z).PosDef)
    (hr : ∀ z, 0≤u z) (hs : ∀ z, u z≤1) :
    Continuous (fun z => solveMix (u z) (A z) (B z) (X z)) := by
  have hi := continuous_matrix_inv_of_pos (fun z => superMix (u z) (A z) (B z))
    (continuous_superMix u A B hu hA hB) (fun z => mix_pos _ (hr z) (hs z) (hp z) (hq z))
  apply continuous_matrix
  intro i j
  simp only [solveMix,unflatten,Matrix.of_apply,Matrix.mulVec,dotProduct,flatten]
  exact continuous_finsetSum _ (fun p _ => (hi.matrix_elem (i,j) p).mul
    (hX.matrix_elem p.1 p.2))

noncomputable def integratedMix (A B X : Mat ι) : Mat ι :=
  integrateEntries 0 1 (fun u => solveMix u A B X)

theorem continuous_integratedMix {Z : Type*} [TopologicalSpace Z]
    (A B X : Z → Mat ι) (hA : Continuous A) (hB : Continuous B)
    (hX : Continuous X) (hp : ∀ z, (A z).PosDef) (hq : ∀ z, (B z).PosDef) :
    Continuous (fun z => integratedMix (A z) (B z) (X z)) := by
  let clamp (u : ℝ) := max 0 (min 1 u)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hl (u : ℝ) : 0≤clamp u := le_max_left _ _
  have hh (u : ℝ) : clamp u≤1 := max_le_iff.mpr ⟨zero_le_one,min_le_left _ _⟩
  have he (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : clamp u=u := by
    rw [uIcc_of_le zero_le_one] at hu
    simp only [clamp,min_eq_right hu.2,max_eq_right hu.1]
  have hcon := continuous_solveMix (Z:=Z×ℝ) (fun p => clamp p.2)
    (fun p => A p.1) (fun p => B p.1) (fun p => X p.1)
    (hc.comp continuous_snd) (hA.comp continuous_fst) (hB.comp continuous_fst)
    (hX.comp continuous_fst) (fun p => hp p.1) (fun p => hq p.1)
    (fun p => hl p.2) (fun p => hh p.2)
  apply continuous_matrix
  intro i j
  have h : Continuous (fun z => ∫ u in (0:ℝ)..1, solveMix (clamp u) (A z) (B z) (X z) i j) :=
    continuous_parametric_intervalIntegral_of_continuous' (hcon.matrix_elem i j) 0 1
  have h' : (fun z => integratedMix (A z) (B z) (X z) i j) =
      (fun z => ∫ u in (0:ℝ)..1, solveMix (clamp u) (A z) (B z) (X z) i j) := by
    funext z
    change (∫ u in (0:ℝ)..1, solveMix u (A z) (B z) (X z) i j) = _
    apply intervalIntegral.integral_congr
    intro u hu
    change solveMix u (A z) (B z) (X z) i j = solveMix (clamp u) (A z) (B z) (X z) i j
    rw [he u hu]
  rw [h']
  exact h

end LiuBound
