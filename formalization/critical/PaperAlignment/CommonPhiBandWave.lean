import PaperAlignment.CommonPhiLowFilter

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiBandWaveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {s : ℝ} {a : RealAxis.HeatSymbol}

variable {n σ : ℝ}

/-- The transition frequencies lie above the logarithmic heat cutoff
and below the microscopic energy cutoff. -/
def bandWeight (a : RealAxis.HeatSymbol) (t σ n : ℝ) (k : Grid 4) : ℝ :=
  if Real.log n / 4 < t*a.ω k ∧ σ^2 * massiveFrequency 1 k ≤ n then 1 else 0

def band (a : RealAxis.HeatSymbol) (t σ n : ℝ) : UnitTorusOperator :=
  torusFourierMultiplier (fun k => (bandWeight a t σ n k:ℂ)) zero_le_one fun k => by
    simp only [bandWeight]
    split <;> simp

theorem band_norm (a : RealAxis.HeatSymbol) (t σ n : ℝ) : ‖band a t σ n‖ ≤ 1 :=
  torusFourierMultiplier_norm_le _ _ _

theorem low_weight (hn : 0 < n) {x : ℝ} (hx : t*x ≤ Real.log n /4) :
    1 ≤ Real.sqrt n * freeHeatSymbol t x ^ 2 := by
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn,freeHeatSymbol,sq,
    ←Real.exp_add,←Real.exp_add,Real.one_le_exp_iff]
  linarith only [hx]

theorem band_cover (a : RealAxis.HeatSymbol) (t σ : ℝ) (hn : 0 < n) (k : Grid 4) :
    1 ≤ bandWeight a t σ n k ^ 2 + Real.sqrt n * freeHeatSymbol t (a.ω k) ^ 2 +
      σ^2/n*massiveFrequency 1 k := by
  have hp := massiveFrequency_pos zero_lt_one k
  by_cases hu : σ^2*massiveFrequency 1 k ≤ n
  · by_cases hv : Real.log n /4 < t*a.ω k
    · rw [bandWeight,if_pos ⟨hv,hu⟩,one_pow]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    exact (low_weight hn (not_lt.mp hv)).trans
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,one_mul]
  exact (not_le.mp hu).le

open private Screen.parseval Screen.diagonal_sum from Critical.GapSymbol
theorem band_split (a : RealAxis.HeatSymbol) (σ : ℝ) (ht : 0 < t) (hn : 0 < n)
    (u : UnitTorusDomain) :
    ‖(u:UnitTorusL2)‖^2 ≤ ‖band a t σ n u‖^2 + Real.sqrt n * ‖Mass.heat a t u‖^2 +
      σ^2/n*free_energy u := by
  have he := Screen.diagonal_sum (bareDomainOperator_repr 1 u)
  refine hasSum_le (fun k => ?_) (Screen.parseval u)
    (((Screen.parseval (band a t σ n u)).add
      ((Screen.parseval (Mass.heat a t u)).mul_left (Real.sqrt n))).add (he.mul_left (σ^2/n)))
  simp only [band,torusFourierMultiplier_repr,Mass.heat_repr a ht,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le,mul_pow,Real.norm_eq_abs,sq_abs,
    ←mul_assoc,←add_mul]
  exact le_mul_of_one_le_left (sq_nonneg _) (band_cover a t σ hn k)

end Micro
end PhiPlane
end Critical.Shield.Prescribed
