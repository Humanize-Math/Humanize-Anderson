import Critical.AnnulusConstantUse
import Critical.ResetChargeLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateMeasureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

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

private theorem response_of_eq {Z Z' : Type} [MeasurableSpace Z] [MeasurableSpace Z']
    (a : Contact Z β) (b : Contact Z' β) (x : Z) (y : Z')
    (hs : a.s = b.s) (ha : a.a = b.a) (hv : a.b.V x = b.b.V y) :
    a.response x = b.response y := by
  have he : a.T x = b.T y := by
    ext f : 1
    rw [Contact.T,Contact.T,hs,ha,RealAxis.HeatSymbol.screened_apply,
      RealAxis.HeatSymbol.screened_apply,Sample.A,Sample.A]
    simp only [LinearMap.add_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
      a.principal,b.principal,ha,hv]
  have hi := a.inverse x
  rw [he] at hi
  have hu : a.G x = b.G y := hi.unique (b.inverse y)
  rw [Contact.response,Contact.response,Contact.base,Contact.base,hu,Contact.S,Contact.S,hs]

theorem response_law (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (ha : A ≤ -w.1)
    {a : Contact (Space Ω) β}
    (hs : Reset.Solution (s.rolling (-w.1) w.2.1) j y a) :
    (ν₀).map (h.contact hj hy).response = (supply P).map a.response := by
  rw [← s.fixed_rolling ha] at hs
  let d := h.readTape hj hy
  have he : a.response = d.response ∘ h.deck j := by
    funext z
    refine response_of_eq a d _ _ ?_ hs.symbol ?_
    · change a.s = -y
      linarith only [hs.time]
    · rw [hs.phase]
      exact (h.play_potential j z).symm
  have hf : (h.contact hj hy).response = d.response ∘ (h.deck j ∘ restore W) := by
    funext z
    exact response_of_eq _ _ _ _ rfl rfl (h.play_potential j (restore W z)).symm
  have hd := h.deck_measurable j
  rw [he,hf,← Measure.map_map d.response_meas hd,← Measure.map_map d.response_meas
    (hd.comp (restore_measurable W))]
  exact congrArg (Measure.map d.response) (m.restore_law W φ h.data.i s.grid j)

end Room
end Gauge
end Critical.Shield.Method.Vary
