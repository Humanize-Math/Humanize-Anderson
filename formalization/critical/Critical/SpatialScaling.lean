import Critical.SpatialBridge

/-! Scale normalization for the two localized pieces of a step. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 120000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

variable {E : Set UnitTorus} {hE : MeasurableSet E}

theorem reduced_norm (b : ℂ) (U : UnitTorusOperator) : ‖b • U‖ ≤ ‖b‖*‖U‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro u
  rw [ContinuousLinearMap.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (U.le_opNorm u) (norm_nonneg _)

theorem scaled_right (h : CellTest a₀ U τ s (1/8) K) (hU : U.adjoint = U)
    (hw : 0 < w) (hb : τ ≤ w^2) (hs : w ≤ s)
    (hx : E ⊆ Metric.closedBall x w) :
    ‖heat a₀ (s^2/4) * ShortLift.R w U * cellProject E hE‖ ≤ K*(s/w)^(1/4:ℝ) := by
  have ht := h.dual hU (by linarith only [sq_nonneg s] : (1/8)*s^2 ≤ s^2/4)
    (by linarith only [sq_nonneg s]) hw hb hs hE hx
  rw [ShortLift.R,mul_smul_comm,smul_mul_assoc]
  refine (reduced_norm (((w^2)⁻¹:ℝ):ℂ) (heat a₀ (s^2/4) * U * cellProject E hE)).trans ?_
  rw [Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by field_simp; ring)

theorem scaled_left (h : CellTest a₀ V τ t (1/8) K) (hK : 0 ≤ K)
    (hw : 0 < w) (hb : τ ≤ w^2) (hs : w ≤ s)
    (hst : s ≤ t) (ht : t^2 ≤ 2*s^2) (hx : E ⊆ Metric.closedBall x w) :
    ‖cellProject E hE * ShortLift.R w V * heat a₀ (s^2/4)‖ ≤ 2*K*(s/w)^(1/4:ℝ) := by
  have hs' := hw.trans_le hs
  have ht' := hs'.trans_le hst
  have hh := h (s^2/4) (by linarith only [ht])
    (by linarith only [pow_le_pow_left₀ hs'.le hst 2,sq_nonneg s]) w hw hb (hs.trans hst) x E hE hx
  have hu : t ≤ 2*s := (sq_le_sq₀ ht'.le (by positivity)).mp
    (by nlinarith only [ht,sq_nonneg s])
  have hd : (t/w)^(1/4:ℝ) ≤ 2*(s/w)^(1/4:ℝ) := by
    refine (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right hu hw.le) (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    rw [mul_div_assoc,Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity)
  rw [ShortLift.R,mul_smul_comm,smul_mul_assoc]
  refine (reduced_norm (((w^2)⁻¹:ℝ):ℂ) (cellProject E hE * V * heat a₀ (s^2/4))).trans ?_
  rw [Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left hd (by positivity))) (by positivity)).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Spatial
