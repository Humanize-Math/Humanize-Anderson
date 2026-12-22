import Critical.SpatialRestartGreenAdd

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenPowersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

variable {N R E H T : ℝ}

theorem root_power (hn : 1 ≤ N) (hr : R ≤ N^(1/10000:ℝ)) :
    2*Real.sqrt (2*(4*R*(3*N^(-1/3:ℝ)))) ≤ 10*N^(-4/25:ℝ) := by
  have hp := zero_lt_one.trans_le hn
  refine le_trans (b:=2*(5*N^(-4/25:ℝ))) (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (le_of_eq (by ring))
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  calc
    _ = 24 * (R*N^(-1/3:ℝ)) := by ring
    _ ≤ 24 * (N^(1/10000:ℝ)*N^(-1/3:ℝ)) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_add hp]
      exact mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
        (by positivity) (by norm_num)

private theorem factor_power (hn : 1 ≤ N) (hr : 0 ≤ R) (hu : R ≤ N^(1/10000:ℝ))
    {m : ℕ} {a : ℝ} (hm : (1/10000:ℝ)*m + a ≤ -7/50) :
    R^m*N^a ≤ N^(-7/50:ℝ) := by
  have hp := zero_lt_one.trans_le hn
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hu m)
    (Real.rpow_nonneg hp.le a)).trans ?_
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hn hm

theorem standard_power (hn : 1 ≤ N) (hr : 0 ≤ R) (hu : R ≤ N^(1/10000:ℝ))
    (hH : 0 ≤ H) (hD : 0 ≤ D) :
    R^3 * L^2 * (2*Real.sqrt (2*(4*R*(3*N^(-1/3:ℝ)))) *
       (D * R^2*(N^(1/100:ℝ)*H))) ≤
      L^2*10*D * (N^(-7/50:ℝ)*H) := by
  have hp := zero_lt_one.trans_le hn
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (root_power hn hu) (by positivity : 0 ≤ D*R^2*(N^(1/100:ℝ)*H)))
      (by positivity : 0 ≤ R^3*L^2)).trans ?_
  have h₀ : R^5*(N^(-4/25:ℝ)*N^(1/100:ℝ)) ≤ N^(-7/50:ℝ) := by
    rw [← Real.rpow_add hp]
    exact factor_power hn hr hu (by norm_num)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ hH)
    (by positivity : 0 ≤ L^2*10*D))

theorem correction_power (hn : 1 ≤ N) (hr : 0 ≤ R) (hu : R ≤ N^(1/10000:ℝ))
    (hH : 0 ≤ H) (hT : E*T ≤ N^(-1/5:ℝ)*H) :
    R^3 * L^2 * (3*E*T) ≤ L^2*3 * (N^(-7/50:ℝ)*H) := by
  have h₀ : R^3 * N^(-1/5:ℝ) ≤ N^(-7/50:ℝ) := factor_power hn hr hu (by norm_num)
  have ht := (mul_le_mul_of_nonneg_left hT (pow_nonneg hr 3)).trans
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right h₀ hH))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ L^2*3))

theorem rare_power (hn : 1 ≤ N) (hr : 0 ≤ R) (hu : R ≤ N^(1/10000:ℝ))
    (hH : 0 ≤ H) (hD : 0 ≤ D) :
    R^3 * L^2 * (D * R^2*(N^(-1/5:ℝ)*H)) ≤ L^2*D * (N^(-7/50:ℝ)*H) := by
  have h₀ : R^5 * N^(-1/5:ℝ) ≤ N^(-7/50:ℝ) := factor_power hn hr hu (by norm_num)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ hH)
    (by positivity : 0 ≤ L^2*D))

end Critical.Shield.Method.Vary.Gauge.Board.Green
