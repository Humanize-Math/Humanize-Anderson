import Critical.AlarmMassSpectrum
import Critical.TangentThirdAlgebra


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

/-- The measured slot norm may keep the heat on an external argument.
The estimate below leaves the full internal connector and its trace intact. -/
def warmWeight (s : ℝ) (k : I) := s*(1+s*frequency k)*Real.exp (s/16*frequency k)

theorem warm_le {s : ℝ} (hs : 0 ≤ s) (k : I) : s*(1+s*frequency k) ≤ warmWeight s k := by
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))

theorem warm_small {s : ℝ} (hs : 0 ≤ s) (k : I) : s ≤ warmWeight s k :=
  (le_mul_of_one_le_right hs
    (le_add_of_nonneg_right (mul_nonneg hs (squareSum_nonneg _)))).trans (warm_le hs k)

theorem warm_monotone {s u : ℝ} (hs : 0 < s) (hu : s ≤ u) (k : I) :
    warmWeight s k ≤ s/u*warmWeight u k := by
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx := hs.trans_le hu
  rw [warmWeight,warmWeight,← mul_assoc,← mul_assoc (s/u),div_mul_cancel₀ _ hx.ne']
  gcongr

private theorem reserve_warm {x : ℝ} (hx : 0 ≤ x) : 1+2*x ≤ 4*Real.exp (x/4) := by
  have hh : Real.exp (x/4) = Real.exp (x/16)^4 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (x/16)) 4)
      (by norm_num : (0:ℝ) ≤ 4))
  nlinarith only [sq_nonneg (3*x-16),pow_nonneg hx 3,pow_nonneg hx 4]

theorem warm_connector (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :
    ‖(multiplier a t k:ℂ)‖ * warmWeight (radiusTime t) k ≤ 8*(radiusTime t)^2 *
      Real.exp (-(radiusTime t/4)*matrixSymbol 1 k) *
      Real.exp (-(radiusTime t/16)*matrixSymbol 1 k) := by
  let s := radiusTime t
  have ht : 0 < s := pos t
  have hz : frequency k ≤ 2*a.ω k :=
    le_trans (by change frequency k ≤ 1+frequency k;linarith) (a.lower k)
  have he : 1+s*frequency k ≤ 4*Real.exp ((s*a.ω k)/4) := by
    refine le_trans ?_ (reserve_warm (mul_nonneg ht.le (a.pos k).le))
    linarith only [mul_le_mul_of_nonneg_left hz ht.le]
  rw [Complex.norm_real,Real.norm_of_nonneg (multiplier_pos a t k).le,multiplier,
    freeHeatSymbol,warmWeight]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he ht.le) (Real.exp_pos _).le) (by positivity :
      0 ≤ 2*s*Real.exp (-s*a.ω k))).trans ?_
  rw [show 2*s*Real.exp (-s*a.ω k)*(s*(4*Real.exp ((s*a.ω k)/4))*Real.exp (s/16*frequency k)) =
      8*s^2*(Real.exp (-s*a.ω k)*Real.exp ((s*a.ω k)/4)*Real.exp (s/16*frequency k)) by ring,
    ← Real.exp_add,← Real.exp_add,mul_assoc (8*_),← Real.exp_add,matrixSymbol_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  change -s*a.ω k+s*a.ω k/4+s/16*frequency k ≤ -(s/4)*(1+frequency k) + -(s/16)*(1+frequency k)
  have hb : 1+frequency k ≤ 2*a.ω k := a.lower k
  linarith only [mul_le_mul_of_nonneg_left hb ht.le,ht]

end Critical.Tangent.Cubic
