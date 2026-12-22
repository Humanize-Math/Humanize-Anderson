import Critical.AnnulusFrozenTensor

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenChangeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

namespace Blend
variable {e : ℝ} {G H : KineticMatrix}

theorem weight_change (he : 0 < e) (hw : |width e a-width e b| ≤ ε) :
    |weight e a-weight e b| ≤ ε/e := by
  let d := 2-width e a/e
  let c := 2-width e b/e
  have hh : |d-c| ≤ ε/e := by
    unfold d c
    rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos he,abs_sub_comm]
    exact div_le_div_of_nonneg_right hw he.le
  have h₀ := (abs_nonneg _).trans hh
  change |max 0 d-max 0 c| ≤ _
  obtain ⟨hl,hu⟩ := abs_sub_le_iff.mp hh
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,← sub_eq_neg_add,sub_le_iff_le_add]
    refine max_le (by linarith only [le_max_left (0:ℝ) d,h₀]) ?_
    exact (sub_le_iff_le_add'.mp hu).trans (add_le_add_right (le_max_right 0 d) _)
  rw [sub_le_iff_le_add]
  refine max_le (by linarith only [le_max_left (0:ℝ) c,h₀]) ?_
  exact (sub_le_iff_le_add.mp hl).trans (add_le_add_left (le_max_right 0 c) _)

theorem near_change (he : 0 < e) (ha : (bounds e a).Nonempty)
    (hb : (bounds e b).Nonempty) (hx : |width e a-width e b| ≤ ε)
    (hw : 0 < weight e b) (k : Grid 4) (hy : |a.ω k - b.ω k| ≤ ε*frequency k) :
    |value e a k - value e b k| ≤ 6*ε*frequency k := by
  have hf := frequency_nonneg k
  have hε := (abs_nonneg _).trans hx
  have h₁ : |(1-weight e a)*(a.ω k-b.ω k)| ≤ ε*frequency k := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (weight_upper he ha))]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (sub_le_self _ (weight_nonneg _ _))).trans hy
  have h₂ : |weight e a*((width e a-width e b)*frequency k)| ≤ ε*frequency k := by
    rw [abs_mul,abs_of_nonneg (weight_nonneg _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (weight_upper he ha)).trans ?_
    rw [abs_mul,abs_of_nonneg hf]
    exact mul_le_mul_of_nonneg_right hx hf
  have h₃ : |(weight e a-weight e b)*(b.ω k-target (width e b) k)| ≤
      4*ε*frequency k := by
    rw [abs_mul,abs_of_nonneg (eq_total hb k).1]
    have hn := (eq_total hb k).2.trans (mul_le_mul_of_nonneg_right
      (show 2*width e b ≤ 4*e by linarith only [narrow he hw]) hf)
    exact (mul_le_mul (weight_change he hx) hn (eq_total hb k).1
      (div_nonneg hε he.le)).trans_eq (by field_simp; ring)
  rw [abs_le] at h₁ h₂ h₃ ⊢
  unfold value
  unfold target at h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

theorem change (hd : 0 < δ) (hu : δ ≤ 1/8) (hG : matrixCube G (1/8))
    (hH : matrixCube H (1/8)) (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (k : Grid 4) :
    |(choose hd hu (matrixHeat G hG)).ω k - (choose hd hu (matrixHeat H hH)).ω k| ≤
      24*ε*frequency k := by
  let e := δ/64
  let a := matrixHeat G hG
  let b := matrixHeat H hH
  have hp : 0 < e := by unfold e; positivity
  have hj : e ≤ 1/2 := by unfold e; linarith only [hu]
  have ha := at_matrix hG hj
  have hb := at_matrix hH hj
  have hg (k : Grid 4) : |a.ω k - b.ω k| ≤ 4*ε*frequency k := matrixSymbol_change he h k
  have hh : 0 ≤ 4*ε := by positivity
  have hm : |width e a-width e b| ≤ 4*ε := abs_sub_le_iff.mpr ⟨
    sub_le_iff_le_add'.mpr (width_le hb hh hg),sub_le_iff_le_add'.mpr
      (width_le ha hh (fun l => by rw [abs_sub_comm]; exact hg l))⟩
  rw [choose_eq hd hu ha,choose_eq hd hu hb,show 24*ε=6*(4*ε) by ring]
  change |value e a k-value e b k| ≤ _
  rcases (weight_nonneg e b).eq_or_lt with h₁ | h₁
  · rcases (weight_nonneg e a).eq_or_lt with h₂ | h₂
    · rw [value,value,←h₁,←h₂,zero_mul,zero_mul,sub_zero,sub_zero]
      exact (hg k).trans (mul_le_mul_of_nonneg_right (by linarith only [hh]) (frequency_nonneg _))
    rw [abs_sub_comm]
    exact near_change hp hb ha (by rw [abs_sub_comm];exact hm) h₂ k
      (by rw [abs_sub_comm];exact hg k)
  exact near_change hp ha hb hm h₁ k (hg k)

end Blend

end Critical.Shield.Frozen

