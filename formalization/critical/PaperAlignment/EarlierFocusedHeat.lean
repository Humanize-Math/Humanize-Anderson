import Critical.TangentSlotNearChoice
import PaperAlignment.EarlierInput

/-! Estimates for heat corrections with the unnormalized probe input.
Both matrix symbols may be chosen separately. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedHeatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1590000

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

variable {γ t C η : ℝ} {a : UnitTorus} {u : H}

theorem earlier_focused_profile {δ : ℝ} (hd : δ ≤ γ)
    (h : CompactInput u a t C γ) : Alarm.Thermal.Profile u a t C δ := by
  refine ⟨h.1,?_⟩
  intro l hl
  obtain ⟨v,hv,he⟩ := h.2 l hl
  refine close_of_inside (show Inside (v:H) a (l*t) from hv) (he.trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hd hl))) ((norm_nonneg _).trans h.1)

theorem earlier_focused_heat (hη : 0 < η) :
    ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ {w S τ C : ℝ} (hτ : 0 < τ),
      0 < S → S ≤ w^2 → 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → τ ≤ S/16 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {x : UnitTorus} {v : H},
      Alarm.Thermal.Profile v x w C η →
      LocalLeg hτ (Screen.corr (matrixHeat G hG) S v) x w κ (B*w^2*C/S^2) := by
  obtain ⟨L,κ,hL,hκ,h⟩ := heat_leg hη
  refine ⟨Alarm.Thermal.factor κ (16*κ)*L,κ,mul_nonneg (Alarm.Thermal.factor_pos (by linarith only [hκ] : 8*κ < 16*κ)).le hL,hκ,?_⟩
  intro w S τ C hτ hS hS' hw hw' hπ ht G hG x v hv
  let l := Real.log (Real.sqrt S)
  have he : Real.exp l = Real.sqrt S := Real.exp_log (Real.sqrt_pos.mpr hS)
  have hr : radiusTime l = S := by unfold radiusTime; rw [he, Real.sq_sqrt hS.le]
  have hw₀ : Real.exp l ≤ w := he.trans_le (Real.sqrt_le_iff.mpr ⟨hw.le,hS'⟩)
  have hs : Slender l := ⟨hw₀.trans hw',
    (mul_le_mul_of_nonneg_left hw₀ (by positivity)).trans hπ⟩
  have hh := h hs hG hκ le_rfl hτ (by rw [hr];exact ht) hw₀ hw' hv
  rw [hr] at hh
  exact leg_le hh (le_of_eq (by ring))

theorem earlier_focused_shift (hη : 0 < η) :
    ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ {w S τ C : ℝ} (hτ : 0 < τ),
      0 < S → S ≤ w^2 → 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → τ ≤ S/16 →
      ∀ {G G' : KineticMatrix} (hG : matrixCube G (1/8)) (hG' : matrixCube G' (1/8))
      {x : UnitTorus} {v : H}, Alarm.Thermal.Profile v x w C η →
      LocalLeg hτ (Screen.corr (matrixHeat G hG) (w^2) v -
        Screen.corr (matrixHeat G' hG') S v) x w κ (B*w^2*C/S^2) := by
  obtain ⟨L,κ,hL,hκ,h⟩ := earlier_focused_heat hη
  refine ⟨2*L,κ,by positivity,hκ,?_⟩
  intro w S τ C hτ hS hS' hw hw' hπ ht G G' hG hG' x v hv
  have hh := h hτ hS hS' hw hw' hπ ht hG' hv
  have hh' := h hτ (sq_pos_of_pos hw) le_rfl hw hw' hπ
    (ht.trans (div_le_div_of_nonneg_right hS' (by norm_num))) hG hv
  have hc := hv.nn
  refine leg_le (leg_sub hh' hh) ?_
  have h₀ := div_le_div_of_nonneg_left (show 0 ≤ L*w^2*C by positivity)
    (sq_pos_of_pos hS) (pow_le_pow_left₀ hS.le hS' 2)
  exact (add_le_add h₀ (le_refl (L*w^2*C/S^2))).trans_eq (by ring)

end Room
end Gauge
end Critical.Shield.Method.Vary