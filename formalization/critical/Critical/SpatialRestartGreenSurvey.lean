import Critical.SpatialRestartGreenTrial
import Critical.SpatialRestartGreenTail
import Critical.TangentFlowPulsePlate
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartGreenSurveyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartGreenSurveySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartGreenSurveyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartGreenSurveyVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

open Alarm.OffBall.Source

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem green_floor (hk : k ≤ endIndex) (hN : 100*Real.log 2 ≤ Real.log N) :
    -A ≤ Real.log (rad k) := by
  have hp := d.fit.pos hk
  rw [← Real.exp_le_exp,Real.exp_log hp]
  have hi := d.restart_floor hk hN
  rw [d.site_time,show -(2*A) = -A + -A by ring,Real.exp_add,←sq] at hi
  exact le_of_sq_le_sq hi hp.le

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem green_entries (hc : Room.PlateEntries W φ m B J R C N)
    (hp : w ∈ Plate β J A) (hv : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hk : k ≤ endIndex) (hN : 100*Real.log 2 ≤ Real.log N)
    (l : ℕ) (hl : 0 < l) (p : PT) :
    Bound (ν₀) l (fun z => physicalHeatSmoothedKernel (Green.cold (d.site hk)) ((d.site hk).field z) p)
      (Arc.weight (rad k) p.1 p.2*(C*Arc.Scale.price (-w.1) l/(rad k)^6)) := by
  have h := hc d.fit.low d.room hp hv (d.restart_level_open hk) (s.scheduled d.fit d.small hk).arc
    (d.green_floor hk hN) (d.radius_upper hk) l hl p
  rw [Real.exp_log (d.fit.pos hk)] at h
  convert h using 4
  change Real.exp (- -Real.log (rad k))^2 = Real.exp (Real.log (rad k))^2
  rw [neg_neg]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
def excessive (hj : j < endIndex) (κ : ℝ) (x : UnitTorus) : Set (ℕ → Ω) :=
  {z | N^(-1/3:ℝ) < Green.pressure (d.site hj.le) z x (rad (j+1)) κ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem excessive_meas (hj : j < endIndex) (κ : ℝ) (x : UnitTorus) :
    MeasurableSet (d.excessive hj κ x) :=
  measurableSet_lt measurable_const (Green.pressure_meas _ _ _ _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem screen_radius (hk : k ≤ endIndex) :
    Real.exp (-(d.site hk).s) = rad k := by
  change Real.exp (- -Real.log (rad k)) = _
  rw [neg_neg,Real.exp_log (d.fit.pos hk)]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem green_survey (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, Room.PlateEntries W φ m B J R C N →
      ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ x : UnitTorus, (Seed.product P : Measure (ℕ → Ω)).real (d.excessive hj g.κ x) ≤
          Real.exp (-(2*N^(1/8:ℝ))) := by
  filter_upwards [g.pressure_tail (μ:=(Seed.product P : Measure (ℕ → Ω))) hC,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2)),
    eventually_ge_atTop (800:ℝ)] with N h hN hn
  intro hc A θ M w s d hp hv j hj hl hu x
  let a := d.site (j:=j+1) hj
  let b := d.site (j:=j) hj.le
  have hl' : b.S ≤ a.S := by
    dsimp only [a,b]
    rw [d.site_time,d.site_time]
    exact pow_le_pow_left₀ (d.fit.pos hj.le).le hl 2
  have hu' : a.S/b.S ≤ N^(1/10000:ℝ) := by
    dsimp only [a,b]
    rwa [d.site_time,d.site_time]
  have he := h (d.fit.low.trans hp.1) (d.fit.pos hj.le) (a:=a) (b:=b) (d.site_time hj.le)
    (d.green_slender hn hj).1 hl' hu'
    (d.green_entries hc hp hv hj.le hN _ (Nat.mul_pos (by decide : 0 < 2) (Green.orderAt_pos (s.pos.trans_le hp.1)))) x
  dsimp only [a] at he
  rw [d.screen_radius] at he
  exact he

end Board
end Gauge
end Critical.Shield.Method.Vary
