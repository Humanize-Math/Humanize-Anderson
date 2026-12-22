import Critical.TangentFlowWarmHat


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmAdapterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

namespace Warm
variable {s : ℝ}

/-- The two real heat multipliers on the exterior planes are retained
in both the ordinary and differentiated readings. -/
def kernel (hs : 0 < s) (V : Op) (i j : I) :=
  ∫ z, (conj (torusOperatorModeFn 1 i z.1) * torusOperatorModeFn 1 j z.2) *
      physicalHeatSmoothedKernel (show 0 < s/32 by positivity) V z
        ∂(volume : Measure UnitTorus).prod volume

def adapted (a : RealAxis.HeatSymbol) (hs : 0 < s) (hu : s ≤ 1) (b : ℝ) (V : Op) : Op :=
  (((b/s)^2:ℝ):ℂ) • ((hat a hs hu).adjoint * V * hat a hs hu)

theorem adapted_norm (a : RealAxis.HeatSymbol) (hs : 0 < s) (hu : s ≤ 1)
    {b : ℝ} (hb : b^2 ≤ s^2) (V : Op) : ‖adapted a hs hu b V‖ ≤ 128^2*‖V‖ := by
  have hh : (b/s)^2 ≤ 1 := by rw [div_pow];exact div_le_one_of_le₀ hb (sq_nonneg _)
  have h₀ := hat_norm a hs hu
  have h₁ : ‖(hat a hs hu).adjoint‖ = ‖hat a hs hu‖ := ContinuousLinearMap.adjoint.norm_map _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro f
  rw [adapted,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  refine (mul_le_of_le_one_left (norm_nonneg _) hh).trans ?_
  refine ((hat a hs hu).adjoint.le_of_opNorm_le (h₁.le.trans h₀) _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((V.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((hat a hs hu).le_of_opNorm_le h₀ f) (norm_nonneg V)))
    (by norm_num : (0:ℝ) ≤ 128)).trans_eq (by ring)

private theorem scalar (s b u v x y : ℝ) (hs : 0 < s) :
    (x*y) * ((b/s)^2 * ((s/u*x) * ((s/v*y) * 1))) = x^2*y^2*(b^2/(u*v)) := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  rw [show (x*y) * ((b*s⁻¹)^2 * ((s*u⁻¹*x) * ((s*v⁻¹*y) * 1))) =
      (s*s⁻¹)^2 * (x^2*y^2*(b^2*(v⁻¹*u⁻¹))) by ring,mul_inv_cancel₀ hs.ne',one_pow,one_mul]

theorem hat_pair (a : RealAxis.HeatSymbol) (hs : 0 < s) (hu : s ≤ 1) (b : ℝ)
    (V : Op) (i j : I) :
    kernel (half_pos hs) (adapted a hs hu b V) i j =
      ((leg s i:ℂ)*leg s j)*((b^2/(cutoffGreenSymbol s (a.ω i)*cutoffGreenSymbol s (a.ω j))) •
        ⟪e i,V (e j)⟫_ℂ) := by
  rw [kernel,← coeff (half_pos hs),adapted,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,hat_mode,hat_mode,map_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.real_smul]
  simp only [← mul_assoc,← Complex.ofReal_mul]
  congr 2
  rw [factor,factor,← leg_half s i,← leg_half s j]
  simpa only [mul_one,sq,mul_assoc] using scalar s b (cutoffGreenSymbol s (a.ω i))
    (cutoffGreenSymbol s (a.ω j)) (leg (s/2) i) (leg (s/2) j) hs

end Warm

end Critical.Tangent.Cubic
