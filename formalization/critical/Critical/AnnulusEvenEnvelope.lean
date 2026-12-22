import Critical.AnnulusEvenSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenEnvelopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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



open Room
local notation "σ₀" => scaling w A (r₀) X

theorem sensor_envelope (hk : k ≤ endIndex) {l : ℕ} (hl : l < s.grid.k)
    (hp : RateProbes s K) {c : ℝ} {p : ℕ} (hn : p ≠ 0) (hh : d.Higher X p H c)
    (hm : sensorCost q K ≤ Real.exp A) (ha : s.Account (Real.exp (2*A))) :
    ∃ Y : (ℕ → Ω) → ℝ, Even.Bound ν₀ p Y (Real.exp ((c+10)*A)*H) ∧
      (∀ z, 0 ≤ Y z) ∧ ∀ᵐ z ∂(ν₀).restrict ((h₀).safe l),
        ∀ x : UnitTorus, d.sensor (X:=X) hk l z x ≤ Y z := by
  let v := forward (r₀) w.2.1.2.1 X
  have hc : 0 ≤ Real.exp (c*A)*H := (norm_nonneg v).trans hh.1
  have he := (hh.2.1 l hl.le).sub (hh.2.2 hk l hl.le) hn
  obtain ⟨Y,hY,hy⟩ := he
  let b := ‖v‖*s.reserve
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) s.reserve_pos.le
  let f z := sensorCost q K * (b + ‖Y z‖)
  have hc' := sensorCost_nn q K
  refine ⟨f,?_,fun z => mul_nonneg hc' (add_nonneg hb (norm_nonneg _)),?_⟩
  · have hs : s.reserve ≤ Real.exp (8*A) := by
      refine ha.reserve.trans_eq ?_
      rw [←Real.exp_nat_mul]
      push_cast
      ring_nf
    have hu := ((Even.Bound.constant (Real.norm_of_nonneg hb).le).add hY.norm hn).scale
      (sensorCost q K)
    rw [Real.norm_of_nonneg hc'] at hu
    refine hu.mono ?_
    have h₁ := mul_le_mul hh.1 hs s.reserve_pos.le hc
    have hd := s.pos
    have h₂ : Real.exp (8*A)+2 ≤ Real.exp (9*A) := by
      rw [show 9*A=8*A+A by ring,Real.exp_add]
      have h₃ : 3 ≤ Real.exp A := by linarith only [s.large,Real.add_one_le_exp A]
      nlinarith only [Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 8*A),h₃]
    refine (mul_le_mul hm (add_le_add h₁ le_rfl) (by exact add_nonneg hb (add_nonneg hc hc))
      (Real.exp_pos _).le).trans ?_
    refine le_trans (b:=Real.exp A*(Real.exp (9*A)*(Real.exp (c*A)*H))) ?_ (le_of_eq ?_)
    · refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right h₂ hc)) (Real.exp_pos _).le
      ring
    rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
    ring_nf
  · filter_upwards [d.state_scale (X:=X) hk hl.le,ae_mono Measure.restrict_le_self hy]
      with z hz hY
    intro x
    refine (d.sensor_bound (X:=X) hk hl hp z x).trans ?_
    rw [hz]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hY.trans (le_abs_self _))) hc'

end Board
end Gauge
end Critical.Shield.Method.Vary

