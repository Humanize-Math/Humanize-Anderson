import PaperAlignment.EarlierNearGlobal

/-! Independent resampling outside a ball. A large endpoint separation itself gives the gain. -/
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

theorem earlier_gradient_boost (hg : 0 ≤ w.2.1.2.1)
    (ha : d.MotionGradient e E κ (w.2.1.2.1*N^(1:ℝ))) :
    d.MotionGradient e E κ (w.2.1.2.1*N^(2:ℝ)) := by
  have hu : w.2.1.2.1*N^(1:ℝ) ≤ w.2.1.2.1*N^(2:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le
      (by norm_num)) hg
  filter_upwards [ha] with z hz h
  obtain ⟨hl,hr⟩ := hz h
  constructor
  · intro p t
    exact (hl p t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) (Real.exp_pos _).le)
  intro p x t ht
  exact (hr p x t ht).trans (mul_le_mul_of_nonneg_right hu (by positivity))

theorem earlier_gradient_remote (hg : 0 ≤ w.2.1.2.1) (hN : 2 ≤ N)
    (hk : 0 < κ) (hγ : 0 < γ) (hγ' : γ ≤ κ)
    (ha : d.MotionGradient e E κ (w.2.1.2.1*N^(1:ℝ)))
    (hb : d.MotionTwin e E γ K₀) (u : PT)
    (hm : 0 ≤ m₀)
    (hn : m₀/2*obsR + m.padding φ (h₀).data.i s.grid (obs) ≤ R) :
    ∀ᵐ z ∂twins W (testing R u.1), z.1 ∈ E → z.2 ∈ E → ∀ t : dir,
      ‖Reading.jump (obsA) z.1 ((h₀).jointRate (π₀) (obs) z.1 t) u -
        Reading.jump (obsA) z.2 ((h₀).jointRate (π₀) (obs) z.2 t) u‖ ≤
        w.2.1.2.1*N^(2:ℝ) * ‖t‖ * Real.exp (-(motionGap γ K₀ A (m₀/2))) := by
  have hN' := zero_lt_one.trans d.fit.positive
  by_cases hx : dist u.1 u.2 ≤ m₀/2*obsR/8
  · filter_upwards [hb u _ _ (by positivity) hx hn] with z hz h₁ h₂ t
    exact (hz h₁ h₂ t).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le
        (by norm_num : (1:ℝ) ≤ 2)) hg) (norm_nonneg _)) (Real.exp_pos _).le)
  let hU := (OffBall.rawInfo W (testing R u.1)).le
  filter_upwards [(Twin.first ν₀ hU).quasiMeasurePreserving.ae ha,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae ha] with z h₁ h₂ a b t
  refine (norm_sub_le _ _).trans ((add_le_add ((h₁ a).1 u t) ((h₂ b).1 u t)).trans ?_)
  rw [←add_mul,←add_mul,←mul_add]
  have hν : N^(1:ℝ)+N^(1:ℝ) ≤ N^(2:ℝ) := by
    rw [Real.rpow_one,Real.rpow_two]
    nlinarith only [hN]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν hg) (norm_nonneg _))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  have ht : m₀/16 ≤ dist u.1 u.2/obsR := (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith only [hx])
  rw [motion_gap_eq hγ]
  have hu : γ/64*(m₀/2) ≤ 2*κ*(dist u.1 u.2/obsR) := by
    linarith only [mul_le_mul_of_nonneg_right hγ' hm,mul_le_mul_of_nonneg_left ht hk.le,
      mul_nonneg hk.le hm]
  rw [neg_mul]
  exact neg_le_neg ((min_le_left _ _).trans hu)

end Board
end Gauge
end Critical.Shield.Method.Vary