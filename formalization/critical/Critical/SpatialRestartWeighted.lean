import Critical.SpatialRestartTorus
import Critical.AnnulusFrozenPriceStep
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartWeightedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartWeightedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartWeightedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartWeightedVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))

variable {d} in
/-- The measured leg square sum, with both spatial weights at one center. -/
def Panel.sum {hk : k ≤ endIndex} (hp : d.Panel hk X) (x : UnitTorus)
    (r κ : ℝ) (z : ℕ → Ω) :=
  tapered (pairVol) (probeFee x r κ) (fun t => hp.read t z)

/-- The short-radius response needs a polynomial number of local balls.
The cost of projecting onto the balls is controlled by one RMS bound. -/
theorem panel_weighted {hk : k ≤ endIndex}
    (hp : d.Panel hk X) (h : d.Proximity hk X ρ ε) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1)
    (hs : (ν₀).real (zone)ᶜ ≤ Real.exp (-256*c)) (he : 0 ≤ ε)
    (x : UnitTorus) {R r κ u : ℝ} (hR : 0 < R) (hr' : 0 < r) (hκ : 0 < κ)
    (hu : 0 ≤ u) (hv : R*r ≤ u*(ρ/4)) :
    Allowance W ρ 128 (hp.sum x r κ)
      ((2*u+5)^4 * ((2*(R*r))^4*((load₀).D k X / (σ₀))))
      ((2*u+5)^4 * ((2*(R*r))^4*(raw))) 0
      ((2*(R*r))^4*(ε+4*(raw)*Real.exp (-c))+Real.exp (-(2*κ/3)*R)*(raw)) := by
  let S := probeWindow x (R*r)
  have ht : MeasurableSet S := probeWindow_meas x
  have hh : ∀ᵐ t ∂(pairVol).restrict S, dist t.2 x ≤ u*(ρ/4) := by
    exact (ae_restrict_mem ht).mono (fun t h => (Metric.mem_ball.mp h.2).le.trans hv)
  have hb := d.panel_rms hp h hρ hr hs hu ((pairVol).restrict S) x hh
  have hz := hb.tapered ht (probeFee_upper x hr' hκ)
    (Real.exp_pos (-(2*κ/3)*R)).le (probeFee_tail x hr' hκ)
    hp.joint (hp.high (0,0)).pos (fun t => (hp.high t).limit (by decide : 128 ≤ 256))
  have hm := probeWindow_mass x (mul_pos hR hr')
  have hs₀ : Real.sqrt ((pairVol).real univ) = 1 := by simp
  rw [hs₀,one_mul] at hz
  refine hz.mono ?_ ?_ le_rfl ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (hp.low (0,0)).pos)
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (hp.high (0,0)).pos)
      (by positivity)
  · exact add_le_add (mul_le_mul_of_nonneg_right hm (by positivity)) le_rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
