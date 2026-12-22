import Critical.SpatialRestartGreenProof
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartGreenSupplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartGreenSupplySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartGreenSupplyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartGreenSupplyVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

theorem green_supply (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hc : 0 ≤ c) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M) {j : ℕ} {X : TangentV} {H : ℝ},
      Regime C N θ → 0 ≤ H → d.Scalable X H c →
      Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
      d.GreenReadings X j H g.κ → d.GreenTrial X j H := by
  obtain ⟨F,γ,hF,hγ,hw⟩ := Room.warm_half_legs q
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| (Gauge.account W φ m B).and
    ((Green.tiny_bill (c+12) hγ F).and (Real.tendsto_exp_atTop.eventually
      ((eventually_ge_atTop (1/β)).and (eventually_ge_atTop (4/β^2)))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (800:ℝ),Green.ready g] with N hn hl hg
  intro A θ M C w s d j X H hr hm h h₁ hh
  obtain ⟨hs,ht,hf,hf'⟩ := hT A (hn.trans d.fit.low)
  refine hh.trial (g:=g) hr hm hl hg (hs s) hf hf' hc h hF.le ht ?_ h₁
  intro hj z x
  let p := s.scheduled d.fit d.small (j:=j+1) hj
  have hh' := d.green_slender (k:=j+1) hl hj
  change Alarm.Thermal.Slender (- -Real.log (Tangent.Radii.radius N A θ (j+1))) at hh'
  rw [neg_neg] at hh'
  exact hw d.room.self_of_nhds p.bound p.arc hh' z x

end Board
end Gauge
end Critical.Shield.Method.Vary
