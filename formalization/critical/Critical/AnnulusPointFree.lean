import Critical.AnnulusPointPass
import Critical.TransitPointReplay


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularPointFreeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}


local notation "Op" => UnitTorusOperator
variable {T : Op}


open Trajectory.FirstContact RealAxis
variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β)
local notation "H" => UnitTorusL2

/-- Left and right conversion of a test source between truncated free inverses.
The order is new time first. -/
def bridge : Op :=
  1 - (a.a.L a.s - b.a.L b.s) * a.a.shortGreen a.s

def ratio (k : I) := cutoffGreenSymbol a.S (a.a.ω k) / cutoffGreenSymbol b.S (a.a.ω k)

def carry (T : Op) :=
  (((b.base/a.base)^2:ℝ):ℂ) • (bridge a b * T * bridge a b)

private theorem div_cutoff {s u₀ : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u₀) :
    1 - (correctionSymbol t u₀ - correctionSymbol s u₀)*cutoffGreenSymbol t u₀ =
      cutoffGreenSymbol t u₀ / cutoffGreenSymbol s u₀ := by
  have he : 1 / cutoffGreenSymbol s u₀ = u₀ + correctionSymbol s u₀ := by
    rw [div_eq_iff (cutoffGreenSymbol_pos hs hu).ne',mul_comm,cutoffGreenSymbol_mul_regularized hs hu]
  rw [div_eq_mul_inv,← one_div (cutoffGreenSymbol s u₀),he]
  linarith only [cutoffGreenSymbol_mul_regularized ht hu]

theorem bridge_repr (h : a.a = b.a) (u : H) (k : I) :
    (torusOperatorFourierBasis 1).repr (bridge a b u) k = (ratio a b k:ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  have hh : b.a.ω k = a.a.ω k := by rw [h]
  rw [bridge,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,
    Pi.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,HeatSymbol.L,HeatSymbol.L,
    HeatSymbol.shortGreen,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,torusFourierMultiplier_repr,hh,ratio,← div_cutoff b.positive a.positive (a.a.pos k)]
  simp only [Contact.S, HeatSymbol.time]
  push_cast
  ring

theorem bridge_inner (h : a.a = b.a) (u v : H) :
    ⟪bridge a b u,v⟫_ℂ = ⟪u,bridge a b v⟫_ℂ := by
  rw [← (torusOperatorFourierBasis 1).repr.inner_map_map (bridge a b u),← (torusOperatorFourierBasis 1).repr.inner_map_map u,lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪(torusOperatorFourierBasis 1).repr (bridge a b u) k,(torusOperatorFourierBasis 1).repr v k⟫_ℂ = ⟪(torusOperatorFourierBasis 1).repr u k,(torusOperatorFourierBasis 1).repr (bridge a b v) k⟫_ℂ
  rw [bridge_repr a b h,bridge_repr a b h,← smul_eq_mul,← smul_eq_mul,
    inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem carry_entry (h : a.a = b.a) (T : Op) (u v : H) :
    ⟪u,carry a b T v⟫_ℂ = (((b.base/a.base)^2:ℝ):ℂ) *
      ⟪bridge a b u,T (bridge a b v)⟫_ℂ := by
  rw [carry,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_smul_right,bridge_inner a b h]

theorem carry_sub (T U : Op) : carry a b (T-U) = carry a b T - carry a b U := by
  rw [carry,carry,carry,mul_sub,sub_mul,smul_sub]

end Critical.Tangent.Reading
