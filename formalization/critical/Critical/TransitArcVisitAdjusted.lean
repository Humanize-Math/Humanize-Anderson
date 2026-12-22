import Critical.TransitArcVisitMeasured

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVisitAdjustedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent

open Lens.FixedTrack



namespace VisitProbe

def multiplier (m : Method q.setup) := 2*crudePrice m + 1

theorem measure_shift {f : Input × ℝ → (ℕ → Ω) → ℝ} {a L Y : ℝ}
    (h : Truncation.Measured ν₀ f w A Y a)
    (hY : 0 ≤ Y) (hlo : Y - 1/4 ≤ crudePrice m) (hhi : crudePrice m ≤ Y + 1/4)
    (hn : 4*Y ≤ L) (hl : L ≤ A) (hu : A ≤ L+1) :
    Truncation.Measured ν₀ f w (L/2) (multiplier m) a := by
  obtain ⟨S,d,h,he⟩ := h
  have hL : 0 ≤ L := by linarith only [hn,hY]
  refine ⟨S,d,⟨h.measurable,h.rare.trans (Real.exp_le_exp.mpr ?_),h.first,h.second,
    h.size.trans (Real.exp_le_exp.mpr ?_),h.samples,h.regular⟩,he⟩ <;> unfold multiplier
  · linarith only [hl,hL,mul_le_mul_of_nonneg_right hhi hL,mul_le_mul_of_nonneg_left hl hY]
  · linarith only [hn,mul_le_mul_of_nonneg_left hu hY,mul_le_mul_of_nonneg_right hlo hL]

theorem half_price (m : Method q.setup) (hb : β ≤ 1/2) :
    crudePrice m.half - 1/4 ≤ crudePrice m ∧ crudePrice m ≤ crudePrice m.half + 1/4 := by
  have ha : historyExponent m.half = historyExponent m := rfl
  have h : m.half.badRate = m.badRate - β/2 := by
    change 2*m.uniformRate switch_exists.choose + β/2 =
      2*m.uniformRate switch_exists.choose + β - β/2
    ring
  have hp := q.beta
  have hl : |m.half.badRate| ≤ |m.badRate| + 1/4 := by
    rw [h]
    linarith only [abs_sub m.badRate (β/2),abs_of_pos (half_pos hp),hb]
  have hu : |m.badRate| ≤ |m.half.badRate| + 1/4 := by
    have hh := abs_add_le m.half.badRate (β/2)
    rw [show m.half.badRate + β/2 = m.badRate by rw [h]; ring,abs_of_pos (half_pos hp)] at hh
    linarith only [hh,hb]
  unfold crudePrice
  rw [ha,sub_le_iff_le_add]
  constructor <;> rw [← max_add_add_right,← max_add_add_right] <;>
    refine max_le_max (max_le_max ?_ ?_) ?_ <;> linarith only [hl,hu]


end VisitProbe
end Gauge
end Critical.Shield.Method.Vary
