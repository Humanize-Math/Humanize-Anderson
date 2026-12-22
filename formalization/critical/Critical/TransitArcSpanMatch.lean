import Critical.TangentSlotTwin
import Critical.TangentFlowPulseTape
import Critical.OriginReadReady

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanMatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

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

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
open Even.Pieces Alarm.OffBall.Collar
variable [StandardBorelSpace Ω]
local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j
local notation "localCost" => m.cost s.grid (⌊A⌋₊:ℝ) j


open RealAxis.HeatSymbol

theorem span_matched (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hu : h.data.i.ε^2 ≤ time (-y)) (x : UnitTorus) {R : ℝ}
    (hR : 8*(max φ.radius 2)*Real.sqrt (time (-y)) ≤ R) :
    ∀ᵐ p ∂Twin.law ν₀ (OffBall.rawInfo W (Metric.closedBall x (R/4))).le,
      matchOn j (slotTape p.1) (slotTape p.2) x (R/16) := by
  have hw := Real.sqrt_pos.mpr (time_pos (-y))
  have hg : 0 < max φ.radius 2 := lt_max_of_lt_right (by norm_num)
  have hr : 0 < R/16 := div_pos ((by positivity : 0 < 8*(max φ.radius 2)*Real.sqrt (time (-y))).trans_le
    hR) (by norm_num)
  have hc : 2*(R/16)+m.padding φ h.data.i s.grid j ≤ R/4 := by
    linarith only [hR,h.read_padding hj hy hu]
  obtain ⟨G,hG,hg⟩ := h.raw_completed hj x hr hc
  let hU := (OffBall.rawInfo W (testing (R/4) x)).le
  filter_upwards [(Twin.first ν₀ hU).quasiMeasurePreserving.ae hg,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae hg,Twin.same ν₀ hU hG] with p ha hb he
  intro l t ht
  exact (ha l t ht).trans ((congrArg (fun u : Method.Tape j => (u l t).re) he).trans
    (hb l t ht).symm)

end Room
end Gauge
end Critical.Shield.Method.Vary
