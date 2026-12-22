import Critical.TangentThirdDuhamel
import Critical.TangentThirdBoard

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThirdPassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

def slots (X : TangentV) (i : ℕ) := (table₀ i).channels X

def meanBill (X : TangentV) (i : ℕ) :=
  |(load₀).m i X|+‖(load₀).z i X‖+(load₀).F i X

def validThird (X : TangentV) (i : ℕ) :=
  Cubic.Price (rad i ^ 2) ((load₀).U i X) (Cubic.third ν₀ (d.slots X i))

def validMean (X : TangentV) (i : ℕ) :=
  Fourth.Thermal.Estimate (Fourth.Thermal.cut i (rad i ^ 2)) (d.meanField i X) (rad i ^ 2 * (load₀).F i X)

/-- The path is not a family of freely chosen prices. Its endpoints are
the actual projected slots at the two upper faces of this annulus. -/
def ThirdPass (X : TangentV) (j : ℕ) (g H : ℝ) : Prop :=
  ∃ D L : ℝ, 0 ≤ D ∧ 0 ≤ L ∧ Cubic.billFactor D L ≤ N^(1/5000:ℝ) ∧
    Cubic.Route ν₀ D g H (d.meanBill X j) (Real.log (rad j)) (d.slots X j)
      (Real.log (rad (j+1))) (d.slots X (j+1)) L

theorem measure_b (j : ℕ) (X : TangentV) :
    (load₀).b j X = (Cubic.variance ν₀ (d.slots X j)).re :=
  s.table_variance d.fit d.small d.room (d.price d.cumulant d.fourth) j X

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem slot_valid (i : ℕ) (hi : i ≤ endIndex) :
    radiusTime (Real.log (rad i)) = rad i ^ 2 := by
  rw [radiusTime,Real.exp_log (d.fit.pos hi)]

variable {d}

theorem ThirdPass.pay (h : d.ThirdPass X j g H) (hj : j < endIndex)
    (hg : 0 < g) (hh : 0 ≤ H) (hp : d.validThird X j) :
    Cubic.Price (rad (j+1)^2) (N^(1/5000:ℝ)*g^3*H)
      (Cubic.third ν₀ (d.slots X (j+1)) - Cubic.third ν₀ (d.slots X j)) ∧
    |d.physicalReadings.b j X - d.physicalReadings.b (j+1) X| ≤ N^(1/5000:ℝ) *
      (d.physicalReadings.U j X + g^3*H + g^2*d.meanBill X j) := by
  obtain ⟨D,L,hd,hl,hc,hr⟩ := h
  have hm := (d.reading_nonnegative X j hj.le).2.2
  have hn : 0 ≤ d.meanBill X j := add_nonneg
    (add_nonneg (abs_nonneg _) (norm_nonneg _)) hm
  have hs : Cubic.Price (radiusTime (Real.log (rad j))) (d.physicalReadings.U j X)
      (Cubic.third ν₀ (d.slots X j)) := by
    rw [d.slot_valid j hj.le]
    exact hp
  have he := hr.duhamel hd hg.le hh hn hl hs hc
  rw [d.slot_valid j hj.le,d.slot_valid (j+1) hj] at he
  rw [d.measure_b,d.measure_b,d.reading_cumulant]
  exact he

theorem ThirdPass.propagate (h : d.ThirdPass X j g H) (hj : j < endIndex)
    (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64)
    (hc : 1 ≤ C) (hh : 0 ≤ H) (hp : d.validThird X j) :
    let b := (hr.geometry d.fit hg hq).budget hr.ready
    let T := d.physicalReadings
    d.validThird X (j+1) ∧
    T.U (j+1) X ≤ b.C*b.d j*T.U j X + b.a*b.g^3*H ∧
    |T.b j X - T.b (j+1) X| ≤ b.a*(T.U j X + b.g^3*H +
      b.g^2*(|T.m j X|+‖T.z j X‖+T.F j X)) := by
  obtain ⟨h₁,h₂⟩ := h.pay hj hg hh hp
  have ha := (hr.geometry d.fit hg hq).step_large j hj
  have hs : rad j ^ 2 ≤ rad (j+1) ^ 2 :=
    pow_le_pow_left₀ (d.fit.pos hj.le).le ((one_le_div (d.fit.pos hj.le)).mp ha) _
  unfold validThird at hp
  have he := (hp.free hs).add h₁
  rw [add_sub_cancel] at he
  exact ⟨he.sharp,s.table_step d.fit d.small d.room (d.bills 0 0) hr hg hq hc X H hj hp h₁,h₂⟩

end Board
end Gauge
end Critical.Shield.Method.Vary


