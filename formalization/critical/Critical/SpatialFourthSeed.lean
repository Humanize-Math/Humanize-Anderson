import Critical.AnnulusFrozenObstacle
import Critical.SpatialFourthLift
import Critical.SpatialFourthQuadratic

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room

variable (h : s.Room w)
local instance spatialFourthSeedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthSeedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}




variable (π : ℕ → H →L[ℝ] RealTorusL2)

theorem initial_l2 (d : H) :
    (∫ x, ‖(-(h.rawMap (h.combined π 0 d 0))) x‖^2 ∂(volume : Measure UnitTorus)) ≤
      (|w.2.1.2.1| *‖π 0 d‖)^2 := by
  let k := π 0 d
  let b := h.channels 0 0
  have he (x : UnitTorus) : ‖(-(h.rawMap (h.combined π 0 d 0))) x‖^2 =
      |w.2.1.2.1|^2 * ((b.lift k).val x)^2 := by
    change ‖-(w.2.1.2.1 • ((b.lift k).val x:ℂ))‖^2 = _
    rw [norm_neg,norm_smul,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs ((b.lift k).val x)]
  simp_rw [he]
  rw [integral_const_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (b.lift_square k) (sq_nonneg _)

/-- The initial Gaussian derivative is controlled uniformly in all
directions by the two spatial fourth powers. -/
theorem frozen_bare :
    ∀ᵐ z ∂ν₀, h.Dry z → ∀ (d : H) (f g : UnitTorusL2) {T : ℝ},
      Spatial.Fourth.Cost f T → Spatial.Fourth.Cost g T →
      ‖⟪h.frozenNoise π 0 z d f, g⟫_ℂ‖ ≤ |w.2.1.2.1| *‖π 0 d‖*Real.sqrt T := by
  have hp := (h.frozen_observed π (Nat.zero_le _)).and (h.accurate 0)
  filter_upwards [hp] with z hz
  intro hs d f g T hf hg
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape 0) (h.measured_tape 0) hp
    (h.tape 0 z) (h.combined π 0 d)
  have l := h.frozen_leg (Nat.zero_le _) hz.1 (fun n => (ha n).1) ht ch
  have hl : h.Leg 0 z θ a (h.frozenNoise π 0 z d) := by
    refine ⟨l.ne,l.small,?_,?_⟩
    · simpa only [h.frozen_zero] using l.price
    · simpa only [h.frozen_zero] using l.slope
  have hd := h.initial_range hl hs (h.raw_initial_chord hz.2 (fun n => (ha n).2) ch)
  let V := -(h.rawMap (h.combined π 0 d 0))
  rw [hd]
  exact hf.bilinear hg V (by positivity) (h.initial_l2 π d)

end Room
end Gauge
end Critical.Shield.Method.Vary
