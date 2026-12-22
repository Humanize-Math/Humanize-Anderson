import Critical.SpatialRestartGreenSurvey

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcGreenTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Alarm.OffBall.Source Tangent.Even
variable {N M K B : ℝ} {μ : Measure Y} [IsFiniteMeasure μ]

theorem Scheme.pressure_half_tail (g : Scheme β B) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ N in atTop, ∀ {M w : ℝ}, N ≤ M → 0 < w → ∀ {a b : Contact Y β},
      b.S = w^2 → Real.exp (-a.s) ≤ 1 → b.S ≤ a.S → a.S/b.S ≤ N^(1/10000:ℝ) →
      (∀ u : PT, Bound μ (2*orderAt M)
        (fun z => physicalHeatSmoothedKernel (cold b) (b.field z) u)
        (Arc.weight w u.1 u.2*(K*Arc.Scale.price M (2*orderAt M)/w^6))) →
      ∀ x : UnitTorus, μ.real {z | N^(-1/3:ℝ) / 2 < pressure b z x (Real.exp (-a.s)) g.κ} ≤
        Real.exp (-(2*N^(1/8:ℝ))) := by
  filter_upwards [pressure_price (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg g.price_nn hK)),eventually_ge_atTop (1:ℝ)]
    with N hh hn
  intro M w hm hw a b hb hu hl hr hv x
  have hp := zero_lt_one.trans_le hn
  have ho := orderAt_pos (hp.trans_le hm)
  have he := g.pressure_estimate a b hw hb x hu hl ho.ne'
    (mul_nonneg hK (Arc.Scale.pos (hn.trans hm) (2*orderAt M)).le) hv
  have hc := hh hm (div_nonneg a.positive.le b.positive.le) hr
  refine le_trans (tail (by positivity : 2*orderAt M ≠ 0)
    (by positivity : 0 < N^(-1/3:ℝ)/2) (he.mono ?_)) ?_
  · linarith only [hc]
  · rw [Real.exp_le_exp,neg_le_neg_iff]
    push_cast
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hp.le hm (by norm_num :
      (0:ℝ) ≤ 1/8)).trans (Nat.le_ceil _)) (by norm_num)


end Critical.Shield.Method.Vary.Gauge.Board.Green
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenHalfFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance arcGreenHalfSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenHalfBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance arcGreenHalfVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

open Alarm.OffBall.Source

omit [StandardBorelSpace Ω] [Nonempty Ω] in
def halfExcess (hj : j < endIndex) (κ : ℝ) (x : UnitTorus) : Set (ℕ → Ω) :=
  {z | N^(-1/3:ℝ) / 2 < Green.pressure (d.site hj.le) z x (rad (j+1)) κ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem halfExcess_meas (hj : j < endIndex) (κ : ℝ) (x : UnitTorus) :
    MeasurableSet (d.halfExcess hj κ x) :=
  measurableSet_lt measurable_const (Green.pressure_meas _ _ _ _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem green_half_survey (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, Room.PlateEntries W φ m B J R C N →
      ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ x : UnitTorus, (Seed.product P : Measure (ℕ → Ω)).real (d.halfExcess hj g.κ x) ≤
          Real.exp (-(2*N^(1/8:ℝ))) := by
  filter_upwards [g.pressure_half_tail (μ:=(Seed.product P : Measure (ℕ → Ω))) hC,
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
