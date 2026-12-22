import Critical.SpatialRestartPerturb
import Critical.TangentSlotPulseLegs
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartCostVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

variable {d} in
theorem Panel.sum_eq {hk : k ≤ endIndex} (hp : d.Panel hk X) :
    ∀ᵐ z ∂ν₀, z ∈ (zone) → ∀ (x : UnitTorus) (r κ : ℝ),
      hp.sum x r κ z = ((d.site hk).S^3/(σ₀)) *
        Real.sqrt (Shot.Thermal.energy (Shot.warm_pos (d.site hk).positive)
          (d.current hk hk X z) (taperLeg x r κ) (taperLeg x r κ)) := by
  filter_upwards [hp.actual] with z hz h x r κ
  unfold Panel.sum
  simp_rw [hz,Set.indicator_of_mem h]
  exact report_tapered (d.site hk).positive _ x r κ (Shot.factor_pos A (r₀) w.2.1.2.1 X)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem leg_price {t b σ p L κ A e x y Y Z : ℝ}
    (ht : 0 < t) (hb : 0 < b) (hσ : 0 < σ)
    (hp : p ≤ b^2) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e)
    (hY : Y = (b^3/σ)*x) (hZ : b*y ≤ σ*Z) :
    t^3*p*((Real.exp κ*(L*A/b^2))^2*x+3*(L*A/b^2)^2*e*y) ≤
      σ*((t^3/b^5)*(Real.exp κ*(L*A))^2*Y+
        (t^3/b^3)*(3*(L*A)^2)*e*Z) := by
  have hh : y ≤ σ*Z/b := by rw [le_div_iff₀ hb,mul_comm]; exact hZ
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (pow_nonneg ht.le 3)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh (by positivity))) (by positivity)).trans_eq ?_
  rw [hY]
  field_simp
  ring

def pulsePrice (t b L A κ : ℝ) := (t^3/b^5)*(Real.exp κ*(L*A))^2

def pulseLoss (t b L A γ : ℝ) := (t^3/b^3)*(3*(L*A)^2)*Real.exp (-(γ*A^2))


end Board
end Gauge
end Critical.Shield.Method.Vary
