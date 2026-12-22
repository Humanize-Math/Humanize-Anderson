import Critical.AnnulusFrozenBlend

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenTensorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

namespace Blend
variable {e : ℝ} {G H : KineticMatrix}

def tensor (G : KineticMatrix) (r w : ℝ) :=
  G - w • (G - (1-r) • (1:KineticMatrix))

theorem tensor_symbol (G : KineticMatrix) (r w : ℝ) (k : Grid 4) :
    matrixSymbol (tensor G r w) k = matrixSymbol G k - w*(matrixSymbol G k - target r k) := by
  have hh : frequency k = matrixForm 1 (periodicFrequency 1 k) := (matrixForm_one _).symm
  have ds (A B : KineticMatrix) (x : Coordinates 4) :
      matrixForm (A-B) x = matrixForm A x - matrixForm B x := by
    simp only [matrixForm,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have sm (v : ℝ) (A : KineticMatrix) (x : Coordinates 4) :
      matrixForm (v • A) x = v*matrixForm A x := by
    simp only [matrixForm,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [matrixSymbol,target,hh,matrixSymbol,tensor,ds,sm,ds,sm]
  ring

theorem tensor_cube (hG : matrixCube G (1/8)) {r w : ℝ} (hr : 0 ≤ r)
    (hw : 0 ≤ w) (hm : w ≤ 1) (hh : 0 < w → r ≤ 1/8) :
    matrixCube (tensor G r w) (1/8) := by
  rcases hw.eq_or_lt with he|he
  · simpa only [tensor,← he,zero_smul,sub_zero] using hG
  intro i j
  obtain ⟨hl,hu⟩ := abs_le.mp (hG i j)
  have hc : |(1-r)*(1:KineticMatrix) i j - (1:KineticMatrix) i j| ≤ 1/8 := by
    rcases eq_or_ne i j with h|h
    · subst j
      rw [Matrix.one_apply_eq,mul_one,sub_right_comm,sub_self,zero_sub,abs_neg,
        abs_of_nonneg hr]
      exact hh he
    rw [Matrix.one_apply_ne h,mul_zero,sub_zero,abs_zero]
    norm_num
  have hl' := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hm)
  have hu' := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hm)
  simp only [tensor,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,abs_le]
  exact ⟨by linarith only [hl',mul_le_mul_of_nonneg_left (abs_le.mp hc).1 hw],
    by linarith only [hu',mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hw]⟩

theorem matrix (hd : 0 < δ) (hu : δ ≤ 1/8) (hG : matrixCube G (1/8)) :
    ∃ H : KineticMatrix, ∃ hH : matrixCube H (1/8),
      choose hd hu (matrixHeat G hG) = matrixHeat H hH := by
  let a := matrixHeat G hG
  let e := δ/64
  have he : 0 < e := by unfold e; positivity
  have hm := at_matrix hG (show e ≤ 1/2 by unfold e; linarith only [hu])
  have hg := tensor_cube hG (he.le.trans (attained hm).1) (weight_nonneg e a)
    (weight_upper he hm) (fun hi => by
      have hh := narrow he hi
      have hl : 2*e ≤ 1/8 := by unfold e; linarith only [hu]
      exact hh.le.trans hl)
  refine ⟨_,hg,?_⟩
  suffices hh : (choose hd hu (matrixHeat G hG)).ω =
      (matrixHeat (tensor G (width e a) (weight e a)) hg).ω by
    generalize choose hd hu (matrixHeat G hG) = u at *
    generalize matrixHeat (tensor G (width e a) (weight e a)) hg = v at *
    cases u; cases v
    simp only at hh
    cases hh
    rfl
  rw [choose_eq hd hu hm]
  funext k
  exact (tensor_symbol G (width e a) (weight e a) k).symm

end Blend

end Critical.Shield.Frozen

