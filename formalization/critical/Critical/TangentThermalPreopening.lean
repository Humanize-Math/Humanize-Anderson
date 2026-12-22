import Critical.TangentThermalPrekinetic
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


def heatPeak := 128*64*exists_physicalHeatVector_norm_le_inverse.choose

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem heat_source (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖Shot.markedSource a x‖ ≤ heatPeak/a.S^2 := by
  let t := a.S/2/32
  have hs := a.positive
  have hp : 0 < t := by unfold t; positivity
  have hr : t ≤ 1 := by unfold t; linarith
  let K := exists_physicalHeatVector_norm_le_inverse.choose
  have hh : ‖physicalHeatVector (L:=1) hp x‖ ≤ K*t⁻¹ :=
    exists_physicalHeatVector_norm_le_inverse.choose_spec.2 hp hr x
  have hy : a.S * ‖Shot.markedSource a x‖ ≤ 128*(K*t⁻¹) := by
    have hg := ((Cubic.Warm.hat a.a a.positive hu).le_of_opNorm_le
      (Cubic.Warm.hat_norm a.a a.positive hu) (physicalHeatVector hp x)).trans
        (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [Shot.hat_source a hu x,norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le] at hg
    exact hg
  refine le_of_mul_le_mul_left (hy.trans_eq ?_) hs
  unfold t K heatPeak
  field_simp
  ring

def seedFactor (q : Plan β) (B : ℝ) :=
  4/β^2 * heatPeak^2 * 8 * (β+q.setup.potential*Room.startFactor B+1)

theorem seed_limit (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j+2 ≤ endIndex)
    {r : ℕ} (hi : j < r) (hv : X.2.2.2 = x.2.2.2)
    (ha : seedFactor q B ≤ A) (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (hu : t ∈ Icc (rtime (j+1)) (rtime (j+2))) (p : Ends) (z : ℕ → Ω) :
    let e := h.geometry d.fit hg hq
    let b := e.budget h.ready
    let H := d.request b e.size x X (j+1)
    let a := (h₀).contact hl ht
    ‖seedMark N A θ w X a p z‖ ≤ A^(oldPower r)*H/(radiusTime t)^3 := by
  intro e b H a
  have hs : a.S = radiusTime t := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hh : a.S ≤ 1 := (h₀).observation_time hl ht
  have hm : ‖a.b.V z‖ ≤ q.setup.potential/s.startTime := (h₀).bounded hl (restore W z)
  have he := seed_propagate N A θ w X a p z hh hm (heat_source a hh)
  rw [hs] at he
  let v := forward (r₀) w.2.1.2.1 X
  have hl' : ‖Trajectory.Body.kinetic v.2.1‖ ≤ A^r * H :=
    d.kinetic_lag h hg hq x X (Nat.le_of_succ_le hj) hi hv
  have hs' : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hl') (pow_pos s.pos _)
  have hp := q.beta
  have hb := s.pos
  have he' : (4/β^2*heatPeak^2)*8*(β+q.setup.potential/s.startTime*radiusTime t+1) ≤
      A*A^(historyWidth r) := by
    refine (mul_le_mul_of_nonneg_left (d.microscopic_cost h hj hi hu) (by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (pow_nonneg s.pos.le _)
  refine he.trans (div_le_div_of_nonneg_right
    ((mul_le_mul he' hl' (norm_nonneg _) (by positivity)).trans ?_) (pow_nonneg (Alarm.Mass.pos t).le _))
  rw [←mul_assoc,←pow_succ',←pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low)
    (by unfold historyWidth oldPower;omega)) hs'

end Board
end Gauge
end Critical.Shield.Method.Vary
