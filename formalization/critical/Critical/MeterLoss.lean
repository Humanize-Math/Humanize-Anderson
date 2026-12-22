import Critical.MeterRisk
import Critical.JointOffFocus

/-! Sufficient estimates for a single physical measurement. The test
uses the actual derivative on a canonical event, with no supplied
version of the noise and no choice of a full-measure set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open RollingNoise.Six

def surface (s : Gauge W φ m B A) := s.surfaces.choose

theorem surface_coupled (s : Gauge W φ m B A) :
    Coupled φ (Seed.copy W 0) s.surface := s.surfaces.choose_spec

theorem clipping (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ B in atTop, OffBall.Clipping W φ (crudePrice m + 2) (B/2) := by
  have hp : 0 ≤ crudePrice m + 2 := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  exact ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
    (OffBall.clipping W φ hp)

namespace Shot

variable (p : s.Shot y) {v : Input} {V : ℝ}

def signed (h : s.Room w) (v : Input) :=
  ∫ z in h.safe (s.grid.firstFace y), p.drift h v s.surface z ∂ν₀

def Checked (w v : Input) (V : ℝ) : Prop :=
  ‖v‖ ≤ Real.exp (8*A) ∧ ∀ h : s.Room w,
    h.Exclusion (s.grid.firstFace y) (crudePrice m) ∧ |p.signed h v| + 5*Real.exp (-A) ≤ V

theorem checked (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ A in atTop, ∀ {w : Input} {s : Gauge W φ m B A} {y : ℝ} (p : s.Shot y)
      (_h : s.Room w) {v : Input} {V : ℝ}, A ≤ -w.1 → p.Checked w v V → p.Measured w v V := by
  obtain ⟨T,ht⟩ := hc
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|] with A ha hk
  intro w s y p h v V hu hm
  obtain ⟨hf,hs⟩ := hm.2 h
  have he := h.safe_meas p.bound
  refine ⟨hm.1,h,s.surface,h.safe (s.grid.firstFace y),s.surface_coupled,he,
    h.safe_price p.bound hk ?_ hf,?_,hs⟩
  · have hl : h.data.i.length = -w.1 := record_length h.pos w.2.1
    have hh := ht h.data.i (ha.trans (hu.trans hl.ge)) h.data.size.strength
    refine hh.trans (Real.exp_le_exp.mpr ?_)
    rw [show crudePrice m+2+1 = crudePrice m+3 by ring]
    exact mul_le_mul_of_nonpos_left (hu.trans hl.ge)
      (by linarith only [crudePrice_ge m,abs_nonneg m.badRate])
  · filter_upwards [ae_restrict_mem he] with z hz
    exact h.safe_good hz

end Shot
end Gauge
end Critical.Shield.Method.Vary
