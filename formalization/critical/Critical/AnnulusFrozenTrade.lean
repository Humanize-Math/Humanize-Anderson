import Critical.AnnulusFrozenJump
import Critical.AnnulusEvenLocal
import Critical.AnnulusBallStages

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenTradeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem frozen_sensor_limit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), Regime C N θ →
      ∀ {c H : ℝ} {X : TangentV} {j : ℕ},
        d.FrozenHigh X 256 H c → (∀ (hj : j < Tangent.Radii.count N A θ), ∀ l ∈ between s N θ j,
          d.FrozenPrice hj X l H c) → d.FrozenPaid X j H := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨L,hL⟩ := eventually_atTop.1 <| (Method.meshes hp q.setup).and
    ((Gauge.account W φ m B).and ((Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (sensorCost q K))).and power_small))
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (credit m * (16 * coefficient β))]
    with N hn hn'
  intro A θ M C s w d hr c H X j hh hs
  obtain ⟨hm,ha,hk,hl⟩ := hL A (hn.trans d.fit.low)
  have he : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  exact d.frozen_sensor_paid hr hh he hk (ha s) hl (hn'.trans d.fit.low) hs


theorem frozen_response_jump (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), Regime C N θ →
      ∀ {H : ℝ} {X : TangentV} {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        d.FrozenHigh X 256 H c →
        (∀ l ∈ between s N θ j, d.FrozenPrice hj X l H c) →
        ∀ x : PT, eLpNorm (d.frozenJump hj X x) 128 (d.frozenPointLaw (j+1)) ≤
          ENNReal.ofReal (jumpLimit N H) := by
  obtain ⟨ε,hε,he⟩ := frozen_edge_square W φ q B
  obtain ⟨L,hL⟩ := eventually_atTop.1 he
  filter_upwards [frozen_sensor_limit W φ m B hp, eventually_ge_atTop ((c+17)/ε),
    eventually_ge_atTop L,eventually_ge_atTop (64*(Reading.pulseCost/β))]
    with N hs ht hl hc
  intro A θ M C s w d hr H X j hj hh hm x
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh.1) (Real.exp_pos _)
  have hi := d.level_open (show j+1 ≤ Tangent.Radii.count N A θ from hj)
  exact d.frozen_jump_paid hj hr hH (hc.trans d.fit.low) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg A))))
    (d.frozen_far hj hr hh hε (ht.trans d.fit.low))
    (hL A (hl.trans d.fit.low) d _ hi) (hs d hr hh (fun _ => hm)) x

end Board
end Gauge
end Critical.Shield.Method.Vary
