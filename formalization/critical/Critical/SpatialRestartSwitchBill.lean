import Critical.SpatialRestartSwitchSurface
import Critical.TransitArcDuoPrice



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderBillFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance switchHeaderBillProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {f σ N : ℝ}

theorem coefficients_turn (hN : 1 ≤ N) (hσ : 0 ≤ σ) :
    reach N * (1/Real.sqrt N) ≤ 1 ∧ reach N * Feed.duoScale N σ ≤ N*σ := by
  have hp := zero_lt_one.trans_le hN
  constructor
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  rw [Feed.duoScale,← mul_assoc,reach,Origin.root,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hN (by norm_num)) hσ

theorem discount_turn (hf : 0 < f) (K : ℝ) :
    ∀ᶠ N : ℝ in atTop, 0 ≤ K*reach N^4 → ∀ {M : ℝ}, N ≤ M →
      ∀ n : ℕ, n ≤ 5 → switchCost (Fin n) * Real.exp (-(f*M)/16) *
        (K*reach N^4)^(2*n-1) * (n:ℝ) * N ≤ Real.exp (-f*N/64) := by
  have h₀ := (isLittleO_pow_exp_pos_mul_atTop 21
    (by positivity : 0 < 3*f/64)).eventuallyLE
  have h₁ : ∀ᶠ N : ℝ in atTop, ∀ n : Fin 6, switchCost (Fin n.val) ≤ N :=
    Filter.eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [h₀,h₁,eventually_ge_atTop |K|,eventually_ge_atTop (5:ℝ),
    reach_large.eventually (eventually_ge_atTop 1)] with N hu hb hk hN hr hK M hM n hn
  have ha : 1 ≤ N := by linarith only [hN]
  have hp := zero_lt_one.trans_le ha
  have hx : switchCost (Fin n) ≤ N := hb ⟨n,by omega⟩
  have hm := switchCost_nonneg (Fin n)
  have he : N^21 ≤ Real.exp (3*f/64*N) := by
    simpa only [Real.norm_of_nonneg (pow_nonneg hp.le 21),Real.norm_of_nonneg (Real.exp_pos _).le]
      using hu
  have hc : (K*reach N^4)^(2*n-1) ≤ (N^2)^9 := by
    apply (le_abs_self _).trans
    rw [abs_pow,abs_mul,abs_of_nonneg (by positivity : 0 ≤ reach N^4)]
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans
      (pow_le_pow_right₀ (one_le_pow₀ ha) (by omega))
    rw [sq]
    exact mul_le_mul hk ((pow_le_pow_right₀ hr (by decide : 4 ≤ 100)).trans
      (reach_le ha)) (by positivity) hp.le
  have hn' : (n:ℝ) ≤ N := le_trans (by exact_mod_cast hn) hN
  calc
    _ ≤ N * Real.exp (-(f*M)/16) * (N^2)^9 * N * N := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le) hc (by positivity) (by positivity)) hn' (by positivity) (by positivity)) hp.le
    _ = N^21 * Real.exp (-(f*M)/16) := by ring
    _ ≤ Real.exp (3*f/64*N)*Real.exp (-(f*M)/16) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ ≤ Real.exp (-f*N/64) := by
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hM hf.le])

end Warm
end Critical.Tangent.Cubic

