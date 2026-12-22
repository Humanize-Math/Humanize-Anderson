import Critical.TangentSlotNearRatio
import Critical.TangentThermalPredefect

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance nearSavingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance nearSavingVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
variable {r κ : ℝ}





variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {Y D : ℝ} {M : Z → ℂ}
  {δ R : ℝ}


open Tangent Tangent.Cubic.Warm

/-- Absorb any fixed power of the record length into a fraction of the
available spatial decay. The degree may depend on the block width. -/
theorem gain_power {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (d : ℕ) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ {A x : ℝ}, 0 < A → A ≤ 2*N → N^(θ/2) ≤ x →
      C*A^d ≤ Real.exp (α*x) := by
  let L := Real.log (|C| *2^d+1)
  have he := (isLittleO_log_rpow_atTop (half_pos hθ)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ) < α/(2*((d:ℝ)+1)) by positivity))
  filter_upwards [he,eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (half_pos hθ)).eventually
    (eventually_ge_atTop (2*L/α))] with N he hn hl A x ha hu hx
  have hn' := zero_lt_one.trans_le hn
  have hp := Real.rpow_pos_of_pos hn' (θ/2)
  have hb : (d:ℝ)*Real.log N ≤ α*x/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*((d:ℝ)+1) by positivity)).mp he
    rw [div_mul_eq_mul_div] at hh
    have hv := (div_le_iff₀ hp).mp hh
    linarith only [hv,Real.log_nonneg hn,mul_le_mul_of_nonneg_left hx hα.le]
  have hL : 2*L ≤ α*x := by
    rw [mul_comm α]
    exact (div_le_iff₀ hα).mp (hl.trans hx)
  calc
    _ ≤ (|C|+0)*(2*N)^d := mul_le_mul ((le_abs_self C).trans (by simp))
      (pow_le_pow_left₀ ha.le hu d) (by positivity) (by positivity)
    _ ≤ (|C| *2^d+1)*N^d := by
      rw [add_zero,mul_pow,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.exp (L+(d:ℝ)*Real.log N) := by
      unfold L
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hn',Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hb,hL])

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
