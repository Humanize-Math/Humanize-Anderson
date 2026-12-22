import Critical.TangentThermalSensorWidth
import Critical.TransitFixedReady
import Critical.AnnulusFrozenExponent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge


open Board

def slotWidth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (K : ℝ) :=
  max (frozen_window W φ q.setup.pos B zero_lt_one K
    (add_nonneg (le_max_left 0 (frozenExponent q m.H K)) (by norm_num : (0:ℝ) ≤ 26))).choose
    (sensorWidth W φ m B K)

theorem signalExponent_eq {r : Plan β} {v : Method r.setup}
    (hδ : q.setup.δ = r.setup.δ) (hM : q.setup.M = r.setup.M)
    (hh : m.H = v.H) (hl : q.setup.loss.K = r.setup.loss.K) :
    frozenExponent q m.H K = frozenExponent r v.H K := by
  unfold frozenExponent
  rw [hδ,hM,hh,hl]

theorem slotWidth_eq {r : Plan β} {v : Method r.setup}
    (hδ : q.setup.δ = r.setup.δ) (hM : q.setup.M = r.setup.M)
    (hh : m.H = v.H) (ha : amplification m = amplification v)
    (hl : q.setup.loss.K = r.setup.loss.K) :
    slotWidth W φ m B K = slotWidth W φ v B K := by
  have he {δ δ' e e' : ℝ} (hd : 0 < δ) (hd' : 0 < δ')
      (he : 0 ≤ e) (he' : 0 ≤ e') (h₁ : δ = δ') (h₂ : e = e') :
      (frozen_window W φ hd B zero_lt_one K he).choose =
      (frozen_window W φ hd' B zero_lt_one K he').choose := by
    subst δ' e'
    rfl
  unfold slotWidth
  rw [sensorWidth_eq hδ ha hl]
  congr 1
  refine he q.setup.pos r.setup.pos
    (add_nonneg (le_max_left 0 _) (by norm_num : (0:ℝ) ≤ 26))
    (add_nonneg (le_max_left 0 _) (by norm_num : (0:ℝ) ≤ 26)) hδ ?_
  rw [signalExponent_eq hδ hM hh hl]

end Gauge
end Critical.Shield.Method.Vary

