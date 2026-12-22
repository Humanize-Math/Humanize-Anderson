import PaperAlignment.EarlierNearSignal
import PaperAlignment.EarlierNearTariff
import PaperAlignment.EarlierNearPairFee
import PaperAlignment.EarlierNearFace
import PaperAlignment.PowerMarkedWindow

/-! Tests for the physical perturbation and a uniform two-sample gate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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

variable {E : Set (ℕ → Ω)} {z : ℕ → Ω} {γ K₀ : ℝ}
open Alarm.OffBall Alarm.Selection

def motionExponent : ℝ := (1/64:ℝ)/8/512

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_test_global (hg : 0 ≤ w.2.1.2.1) (hk : 0 < κ)
    (h : (h₀).GlobalJump (last+1) (obs) z (obsA) κ (obsR) (w.2.1.2.1*N^motionExponent))
    (p : PT) (u : dir) :
    ‖Reading.jump (obsA) z ((h₀).jointRate (π₀) (obs) z u) p‖ ≤
      w.2.1.2.1*(gradientSize (A^(1/64:ℝ)) 1)^3*‖u‖ := by
  have hn := d.fit.positive
  have hA := d.fit.low
  have hs : N^motionExponent ≤ (gradientSize (A^(1/64:ℝ)) 1)^3 := by
    rw [←(order_power s.pos.le (1/64:ℝ) 0).1]
    have he := Real.rpow_le_rpow (zero_lt_one.trans hn).le hA
      (by unfold motionExponent; norm_num : 0 ≤ motionExponent)
    exact he.trans (le_self_pow₀ (Real.one_le_rpow (hn.le.trans hA)
      (by unfold motionExponent; norm_num : 0 ≤ motionExponent)) (by decide : (3:ℕ) ≠ 0))
  refine (h p u).trans ((mul_le_of_le_one_right
    (by have := zero_lt_one.trans hn; positivity) (Real.exp_le_one_iff.mpr ?_)).trans ?_)
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hk]) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hg) (norm_nonneg _)

theorem earlier_gradient_mono (hg : 0 ≤ w.2.1.2.1)
    (ha : d.MotionGradient e E κ (w.2.1.2.1*N^motionExponent))
    {F : Set (ℕ → Ω)} (hF : F ⊆ E) :
    d.MotionGradient e F κ (w.2.1.2.1*N^(1:ℝ)) := by
  have hu : w.2.1.2.1*N^motionExponent ≤ w.2.1.2.1*N^(1:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le
      (by unfold motionExponent; norm_num)) hg
  filter_upwards [ha] with z hz h
  obtain ⟨hl,hr⟩ := hz (hF h)
  constructor
  · intro p t
    exact (hl p t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) (Real.exp_pos _).le)
  intro p x t ht
  exact (hr p x t ht).trans (mul_le_mul_of_nonneg_right hu (by positivity))

def MotionTwin (E : Set (ℕ → Ω)) (γ K₀ : ℝ) :=
  ∀ (u : PT) (m₀ R : ℝ), 0 ≤ m₀ → dist u.1 u.2 ≤ m₀*obsR/8 →
    m₀*obsR + m.padding φ (h₀).data.i s.grid (obs) ≤ R →
    ∀ᵐ z ∂twins W (testing R u.1), z.1 ∈ E → z.2 ∈ E → ∀ t : dir,
      ‖Reading.jump (obsA) z.1 ((h₀).jointRate (π₀) (obs) z.1 t) u -
        Reading.jump (obsA) z.2 ((h₀).jointRate (π₀) (obs) z.2 t) u‖ ≤
        w.2.1.2.1*N^(1:ℝ) * ‖t‖ * Real.exp (-(motionGap γ K₀ A m₀))

end Board
end Gauge
end Critical.Shield.Method.Vary