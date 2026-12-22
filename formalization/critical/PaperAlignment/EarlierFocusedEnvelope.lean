import PaperAlignment.EarlierFocusedHistory
import Critical.SpatialRestartHigh
import Critical.AnnulusEvenSensor

/-! A single L^128 global majorant for the scaled states of any given restart. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedEnvelopeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}


variable {X : TangentV} {H₁ : ℝ}
local notation "σ₀" => scaling w A (r₀) X

theorem earlier_focus_envelope (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (h : d.ThermalReserve 256)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H₁) (hs : scaling w A (r₀) X ≤ H₁) :
    ∃ U : (ℕ → Ω) → ℝ,
      Bound ν₀ 128 U (((s.grid.k:ℝ)+1)*(2*(Real.exp ((historyExponent m+39)*A)*H₁))) ∧
      ∀ᵐ z ∂ν₀, 0 ≤ U z ∧ ∀ j ≤ s.grid.k, z ∈ d.room.self_of_nhds.safe j →
        scaling w A (r₀) X*‖d.state hi X z j‖ ≤ U z := by
  classical
  let I := Finset.range (s.grid.k+1)
  let c := Real.exp ((historyExponent m+39)*A)*H₁
  have hh (j) (hj : j ∈ I) : ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ 128 U (2*c) ∧
      ∀ᵐ z ∂ν₀, 0 ≤ U z ∧ (z ∈ d.room.self_of_nhds.safe j →
        (scaling w A (r₀) X)*‖d.state hi X z j‖ ≤ U z) := by
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h₁ := (h.jet X j hj').mono (show Real.exp ((historyExponent m+10)*A)*‖forward (r₀) w.2.1.2.1 X‖ ≤ c from mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [] : historyExponent m + 10 ≤ historyExponent m + 39) s.pos.le))
      hv (norm_nonneg _) (Real.exp_pos _).le)
    have h₂ := (h.response X hi j hj').mono
      (show Real.exp ((historyExponent m+39)*A)*scaling w A (r₀) X ≤ c from mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
    obtain ⟨U,hU,hu⟩ := h₁.sub h₂ (by decide)
    refine ⟨U,(hU.limit (by decide)).mono (by rw [two_mul]),?_⟩
    filter_upwards [hu,(ae_restrict_iff' (d.room.self_of_nhds.safe_meas hj')).mp
      (d.state_scale (X:=X) hi hj')] with z hz he
    exact ⟨(norm_nonneg _).trans hz,fun hz' => (he hz').trans_le hz⟩
  choose! U hU hu using hh
  have hh' := Bound.sum (C:=fun _ => 2*c) (T:=U) (by decide : (128:ℕ) ≠ 0) I hU
  simp only [Finset.sum_const,nsmul_eq_mul] at hh'
  have he : (I.card:ℝ) = (s.grid.k:ℝ)+1 := by simp [I]
  rw [he] at hh'
  refine ⟨_,hh',?_⟩
  filter_upwards [(ae_ball_iff I.countable_toSet).mpr hu] with z hz
  have hn := fun j hj => (hz j hj).1
  refine ⟨Finset.sum_nonneg hn,?_⟩
  intro j hj hsafe
  have hj' : j ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact ((hz j hj').2 hsafe).trans (Finset.single_le_sum (f:=fun i => U i z) hn hj')

end Board
end Gauge
end Critical.Shield.Method.Vary