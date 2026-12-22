import Critical.SpatialRestartGreenBudget

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenSpeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Alarm.OffBall.Source
variable {N M K R : ℝ}

/-- The moment order is taken at the actual physical length. -/
def orderAt (M : ℝ) : ℕ := ⌈M^(1/8:ℝ)⌉₊

theorem orderAt_pos (hm : 0 < M) : 0 < orderAt M :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hm _)

theorem low_price :
    ∀ᶠ M : ℝ in atTop, Arc.Scale.price M (2*orderAt M) ≤ 3*M^(-7/16:ℝ) := by
  have ht := (isLittleO_log_rpow_rpow_atTop ((8:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/8)).tendsto_div_nhds_zero.const_mul (256:ℝ)
  simp only [Real.rpow_natCast,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1:ℝ)] with M hh hl hm
  have hp := zero_lt_one.trans_le hm
  have h₁ : 1 ≤ M^(1/8:ℝ) := Real.one_le_rpow hm (by norm_num)
  have h₂ : (1+Real.log M)^8 ≤ M^(1/8:ℝ) := by
    have hu := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ 1 + Real.log M)
      (by linarith only [hl] : 1+Real.log M ≤ 2*Real.log M) 8
    rw [mul_pow] at hu
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hh
    exact hu.trans (by norm_num; exact hh)
  have h₃ : (orderAt M:ℝ) ≤ 2*M^(1/8:ℝ) := by
    unfold orderAt
    have ht' := Nat.ceil_lt_add_one (by positivity : 0 ≤ M^(1/8:ℝ))
    linarith only [h₁, ht']
  apply le_of_sq_le_sq _ (by positivity)
  rw [Arc.Scale.price_sq hm, mul_pow, ←Real.rpow_mul_natCast hp.le,
    show (-7/16:ℝ)*↑(2:ℕ) = 1/8-1 by norm_num,Real.rpow_sub hp,Real.rpow_one]
  unfold scalar
  push_cast
  field_simp
  apply div_le_div_of_nonneg_right _ hp.le
  linarith only [h₂,h₃,h₁]

theorem pressure_price (hK : 0 ≤ K) :
    ∀ᶠ N in atTop, ∀ {M R : ℝ}, N ≤ M → 0 ≤ R → R ≤ N^(1/10000:ℝ) →
      K*R*Arc.Scale.price M (2*orderAt M) ≤ N^(-1/3:ℝ)*Real.exp (-1) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 low_price
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).eventually
      (eventually_ge_atTop (K*3/Real.exp (-1)))] with N ha hn h M R hm hr hu
  have hp := zero_lt_one.trans_le hn
  have h₁ := (div_le_iff₀ (Real.exp_pos _)).mp h
  have h₂ := (hA M (ha.trans hm)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hp hm (by norm_num : (-7/16:ℝ) ≤ 0)) (by norm_num))
  calc
    _ ≤ K*N^(1/10000:ℝ)*(3*N^(-7/16:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu hK) h₂ (Real.sqrt_nonneg _) (by positivity)
    _ = (K*3)*(N^(1/10000:ℝ)*N^(-7/16:ℝ)) := by ring
    _ ≤ (N^(1/20:ℝ)*Real.exp (-1))*(N^(1/10000:ℝ)*N^(-7/16:ℝ)) := by gcongr
    _ ≤ _ := by
      rw [mul_right_comm, ←Real.rpow_add hp, ←Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (Real.exp_pos _).le

end Critical.Shield.Method.Vary.Gauge.Board.Green
