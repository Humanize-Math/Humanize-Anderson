import Critical.TangentThermalOutlier
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalLivingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

/-- Only a rough local sixteenth moment is needed on strips after the
initial one. The high-accuracy transported estimate comes from the earlier
heat charge, and all three insertion terms are paid simultaneously. -/
def RoughStrip (X : TangentV) (hj : j+1 < endIndex) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices (j+1)) (indices (j+2)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime (j+1)) (rtime (j+2)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      ∀ p : Ends, Capped ν₀ 16 (d.testedMark X (lagged hj) h₁ hx p)
        (Real.exp (A/2000)*H/(radiusTime b)^3)

def StripBound (X : TangentV) (hj : j+1 < endIndex) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices (j+1)) (indices (j+2)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime (j+1)) (rtime (j+2)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      ∀ p : Ends, Capped ν₀ 8 (d.testedMark X (lagged hj) h₁ hx p)
        (Cubic.Warm.reach N*H/(radiusTime b)^3/4)

theorem living (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    θ ≤ 1/5000000000 → d.Pulses → Regime C N θ →
    ∀ {i : ℕ} (hj : i+1 < Tangent.Radii.count N A θ) (X : TangentV) {H : ℝ}, 0 ≤ H →
      d.Scalable X H c → d.Allow X hj H → d.RoughStrip X hj H → d.StripBound X hj H := by
  obtain ⟨γ,hγ,hy⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and (hy.and ((strip_exception q.setup.loss.K).and
      ((strip_budget hγ c).and
        (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ)] with N hN hn
  intro A θ M C w s d he hp h i hj X H hh hs ha hw l hl t hx hu h₁ p
  obtain ⟨hr,hp',h₃,h₄,hβ⟩ := h₀' A (hN.trans d.fit.low)
  have hc := hp' d.room.self_of_nhds h₁ hx (hr s) (d.narrow hn hj hu.2)
  have ht := d.interval_strip h hj he h₁ hx hu
  have hf := d.few_pulses hj hp hl.2 h₃
  have hi := (d.level_le hj.le (Nat.le_succ i) h).trans hl.1
  have h₂ : radiusTime t ≤ 1 := by
    have hu := d.room.self_of_nhds.observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  exact hs.charge_strip hj h₁ hx (hr s) hβ hc h hi ht p ha hu hf
    (fun hE hE' => h₄ d.fit.positive.le hE hE' hh (Alarm.Mass.pos t) h₂)
    (hw l hl t hx hu p)

end Board
end Gauge
end Critical.Shield.Method.Vary
