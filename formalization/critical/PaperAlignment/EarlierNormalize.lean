import PaperAlignment.EarlierCoefficient
import PaperAlignment.EarlierTrue

/-! Convert a preimage pairing into an integral of the dimensionless earlier report. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


variable {L : ℝ}


open Tangent
variable {p : PT} {A a b u B₀ σ γ Z : ℝ}

theorem coeff_normalize (hb : 0 < b) (hu : 0 ≤ u) {K : PT → ℂ}
    (hK : PriceKernel p r κ M K)
    (h : ∀ T : Op, ‖⟪f,T g⟫_ℂ - ∫ z, K z * physicalHeatSmoothedKernel (Shot.warm_pos hb) T z ∂ν₂‖ ≤
      E*‖T‖) :
    ∃ V : PT → ℂ, PriceKernel p r κ (u/b^3*M) V ∧
      ∀ T : Op, ‖(u:ℂ)*⟪f,T g⟫_ℂ - ∫ z, V z * Reading.report hb T z ∂ν₂‖ ≤
        u*(E*‖T‖) := by
  refine ⟨_,hK.scale (div_nonneg hu (pow_nonneg hb.le _)),?_⟩
  intro T
  have he (z : PT) :
      ((u/b^3:ℝ):ℂ)*K z * Reading.report hb T z =
        (u:ℂ)*(K z*physicalHeatSmoothedKernel (Shot.warm_pos hb) T z) := by
    unfold Reading.report
    rw [Complex.ofReal_div,Complex.ofReal_pow]
    have hn : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul,←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
  exact mul_le_mul_of_nonneg_left (h T) hu

theorem coeff_scale {n : ℕ} (hA : 0 ≤ A) (hr : 0 < r) (ha : a = r^2) (hb : 0 < b)
    (hp : u ≤ b^2) (hh : a/b ≤ A^n) :
    (a^3*u)/b^3*(B₀*r^2*(L*A^3/b^2))^2 ≤
      (B₀*L)^2 * A^(n*5+6) := by
  have ht : 0 ≤ a := (sq_nonneg _).trans_eq ha.symm
  have he : 0 ≤ a/b := by positivity
  calc
    _ ≤ (a^3*b^2)/b^3*(B₀*r^2*(L*A^3/b^2))^2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (pow_nonneg ht _)) (by positivity)) (sq_nonneg _)
    _ = (B₀*L)^2*((a/b)^5*A^6) := by rw [←ha];field_simp;ring
    _ ≤ _ := by
      rw [pow_add,pow_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hh 5)
        (by positivity)) (sq_nonneg _)

theorem coeff_loss {y : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ≤ b^2)
    (hy : 0 ≤ y) :
    (a^3*u)*(3*(L*A^3/b^2)^2*Real.exp (-(γ*A^2))*y) ≤
      pulseLoss a b (L*A^2) A γ*(b*y) := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (pow_nonneg ha.le 3))
    (by positivity)).trans_eq ?_
  unfold pulseLoss
  field_simp
  ring

end Gauge.Board
end Critical.Shield.Method.Vary