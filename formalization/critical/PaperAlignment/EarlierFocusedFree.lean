import PaperAlignment.EarlierFocusedHeat

/-! The free part of a probe returned to the old boundary has size at most
a constant times the square of the time ratio. Its difference gains the
square root of the local inverse-column error. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedFreeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1980000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2



open Alarm.Thermal
open Board


def earlierFocusedLeg (P Q : UnitTorusOperator) (f g : H) := f-(P g-Q g)

theorem earlier_focused_free {C D η J : ℝ} (hη : 0 < η) (hC : 0 < C) (hD : 0 < D) (hJ : 0 < J) :
    ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ {t S τ E : ℝ} (hτ : 0 < τ),
      0 < S → S ≤ t → t ≤ 1 → 2*Real.pi*Real.sqrt t ≤ 1 → τ ≤ S/16 →
      ∀ {G G' : KineticMatrix} (hG : matrixCube G (1/8)) (hG' : matrixCube G' (1/8))
      {x : UnitTorus} {v f : H}, LocalLeg hτ f x (Real.sqrt t) 1 J →
      CompactInput v x (Real.sqrt t) (t*C) η →
      let P := Screen.corr (matrixHeat G hG) t
      let Q := Screen.corr (matrixHeat G' hG') S
      LocalLeg hτ (earlierFocusedLeg P Q f v) x (Real.sqrt t) κ (B/(S/t)^2) ∧
        ∀ {v' : H}, CompactInput v' x (Real.sqrt t) (t*C) η → 0 ≤ E → E ≤ 1 →
        ‖v-v'‖ ≤ t*D*E^2 →
        LocalLeg hτ (earlierFocusedLeg P Q f v - earlierFocusedLeg P Q f v')
          x (Real.sqrt t) κ (B/(S/t)^2*E) := by
  obtain ⟨L,κ,hL,hκ,h⟩ := earlier_focused_shift (half_pos hη)
  let B := J+L*(2*C+D)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,min κ 1,hB.le,by positivity,?_⟩
  intro t S τ E hτ hS hS' ht hπ ht' G G' hG hG' x v f hf hv P Q
  have ht₀ := hS.trans_le hS'
  have hr := Real.sqrt_pos.mpr ht₀
  have hr' : Real.sqrt t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht⟩
  have he := Real.sq_sqrt ht₀.le
  have hh := h hτ hS (hS'.trans_eq he.symm) hr hr' hπ ht' hG hG'
    (earlier_focused_profile (half_le_self hη.le) hv)
  rw [he] at hh
  constructor
  · have hJ' : J ≤ J/(S/t)^2 := by
      exact le_div_self hJ.le (by positivity)
        (pow_le_one₀ (by positivity) ((div_le_one ht₀).mpr hS'))
    refine leg_le (leg_sub (trim_leg hr hr' (min_le_right κ 1) le_rfl hf)
      (trim_leg hr hr' (min_le_left κ 1) le_rfl hh)) ?_
    have hl : L*C ≤ L*(2*C+D) := mul_le_mul_of_nonneg_left (by linarith only [hC,hD]) hL
    have hh₀ : L*t*(t*C)/S^2 = (L*C)/(S/t)^2 := by field_simp <;> ring
    rw [hh₀]
    unfold B
    rw [add_div]
    exact add_le_add hJ' (div_le_div_of_nonneg_right hl (by positivity))
  intro v' hv' hE hE' hd
  have hp := (earlier_focused_profile le_rfl hv).twin_sub
    (earlier_focused_profile le_rfl hv') hE hE' (mul_nonneg ht₀.le hD.le) hd
  have hh' := h hτ hS (hS'.trans_eq he.symm) hr hr' hπ ht' hG hG' hp
  rw [he,map_sub,map_sub,sub_sub_sub_comm] at hh'
  obtain ⟨g,hg,hg'⟩ := trim_leg hr hr' (min_le_left κ 1) le_rfl hh'
  refine ⟨-g,?_,?_⟩
  · rw [map_neg,norm_neg]
    refine hg.trans ?_
    have h₀ : L*t*((2*(t*C)+t*D)*E)/S^2 = L*(2*C+D)/(S/t)^2*E := by
      field_simp <;> ring
    rw [h₀]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left hJ.le) (sq_nonneg _)) hE
  rw [map_neg,←hg']
  unfold earlierFocusedLeg P Q
  abel

end Room
end Gauge
end Critical.Shield.Method.Vary