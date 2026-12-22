import Critical.TransitArcGreenInnerStage
import Critical.TransitArcGreenTrue
import Critical.TransitArcGreenPlateau
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenStageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}


open Critical.Collar
open Board.Green
variable {k n : ℕ} {x : UnitTorus} {z z' : ℕ → Ω} {r a b F D₁ : ℝ}
local notation "PT" => UnitTorus × UnitTorus
local notation "costC" => Critical.Collar.loss heatCost
local notation "costK" => Real.sqrt (1+2*costC)

def localFee (D : ℝ) := comparisonCost (costC+3) costK D

theorem localFee_nn (D : ℝ) : 0 ≤ localFee D := comparisonCost_nn _ (Real.sqrt_nonneg _)

theorem green_stage (hk : k ≤ s.grid.k) (hy : y ∈ s.grid.arc k) (hj : j ≤ k)
    (ht : ∀ i, j ≤ i → i < k → s.grid.t k ≤ A^n*s.grid.t (i+1))
    (ha : 0 < a) (hc : Critical.Collar.Profile.layouts.choose*a ≤ r) (hu : r ≤ 1)
    (hs : 14*r+Real.sqrt (s.grid.t k) ≤ A^2*Real.sqrt (s.grid.t k))
    (hR : 2*Real.pi*R < r) (hj' : s.grid.t j ≤ a^2)
    (hF : 1 ≤ F) (hD : 0 ≤ D₁)
    (hl : (F⁻¹)^20*(h.contact hk hy).S ≤ a^2) (ha' : a^2 ≤ (F⁻¹)^12*(h.contact hk hy).S)
    (hr : 16*r ≤ b/F^8) (hs' : s.startTime ≤ (b/F^8)^2)
    (he : h.Quiet k n x z')
    (hx : Critical.Collar.Exterior ((h.stage k).A (restore W z)) ((h.stage k).A (restore W z')) x R)
    (hz : ColumnTest (h.contact hk hy) z s.startTime b D₁)
    (hz' : ColumnTest (h.contact hk hy) z' s.startTime b D₁) (p : PT) :
    let c := h.contact hk hy
    ‖physicalHeatSmoothedKernel (cold c) (c.field z - c.field z') p‖ ≤
      localFee D₁ * (F⁻¹)^4 / c.S^3 := by
  intro c
  have hd : 0 ≤ heatCost := by unfold heatCost; positivity
  have hd' : 0 ≤ costC := by unfold Critical.Collar.loss; positivity
  have h₀ := Critical.Collar.Profile.layouts.choose_spec
  have hr' := (mul_pos h₀.1 ha).trans_le hc
  obtain ⟨hq,L,hL,hk',⟨d⟩⟩ := h₀.2 ha hc x
  obtain ⟨Q,hQ,⟨hp⟩⟩ := ball_plateau x hr' hu
  have hF' := zero_lt_one.trans_le hF
  have he' : a^2 ≤ c.S := ha'.trans (mul_le_of_le_one_left c.positive.le
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hF)))
  have hg := Board.Green.boost_small c z' (sq_pos_of_pos ha) he'
  have hi := h.inside_stage hk hj ht hr' hu hs he
  have hm := allowance (h.stage j) (restore W z') h.cube (h.kinetic_stage j)
    ha (h.stage_prepared (hj.trans hk) ha hj' z') hd hL hk'
  obtain ⟨g,hs₀⟩ := d.inner_geometry hp hQ hd' hi ((h.stage k).symmetric (restore W z'))
    ((h.stage j).symmetric (restore W z')) (h.stage_speed (hj.trans hk) ha hj' (restore W z') _ hq)
    hm hg (hx.high hr' hu hR)
  exact Board.Green.local_difference c (z:=z) (z':=z') p g (by positivity) hQ (Real.sqrt_nonneg _)
    hg hs₀ hF' hD hl ha' (hz' hF hs' hp hr) (hz hF hs' hp hr)

end Room
end Gauge
end Critical.Shield.Method.Vary
