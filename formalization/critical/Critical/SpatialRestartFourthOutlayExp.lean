import Critical.SpatialRestartFourthOutlay

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticOutlayExpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


variable {M d H σ : ℝ}

theorem absorb (hσ : 0 < σ) (he : 8*σ < ε) :
    ∀ᶠ M : ℝ in atTop, M^14 * Real.exp (198000000*M^(8*σ)) ≤ Real.exp (M^ε) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),log_cost hσ 14 0,
    (tendsto_rpow_atTop (by linarith : 0 < ε-8*σ)).eventually
      (eventually_ge_atTop (198000001:ℝ))] with M hm hi hu
  have hp := zero_lt_one.trans_le hm
  have hh : M^14 = Real.exp (14*Real.log M) := by
    rw [show (14:ℝ)=(↑(14:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]
  rw [hh,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl := Real.rpow_le_rpow_of_exponent_le hm (by linarith : σ ≤ 8*σ)
  have hc := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ M^(8*σ))
  rw [←Real.rpow_add hp,sub_add_cancel] at hc
  linarith only [hi,hl,hc]

theorem micro_limit (hm : 132000000 ≤ M) (hσ : 0 < σ) (hu : σ ≤ 1/100)
    (hD : 0 ≤ D) (hc : D ≤ M^(9*σ)) (hn : (n:ℝ) ≤ 3*M)
    (ha : M^14 * Real.exp (198000000*M^(8*σ)) ≤ Real.exp (M^ε))
    (hB : 0 ≤ B) (hb : B ≤ M) (hk : (k:ℝ) ≤ 4*M) :
    B * k^4 * (1+outlayFee D (M^(-1+8*σ)) n) ≤ Real.exp (M^ε) := by
  have hp : 0 < M := by linarith
  have hl : (k:ℝ) ≤ M^2 := hk.trans (by nlinarith)
  refine (mul_le_mul_of_nonneg_left (outlay_bound hm hσ hu hD hc hn)
    (by positivity : 0 ≤ B*(k:ℝ)^4)).trans ?_
  have hi := mul_le_mul hb (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 4)
    (by positivity) hp.le
  refine (mul_le_mul_of_nonneg_right hi (by positivity)).trans ?_
  convert ha using 1
  ring

end Critical.Shield.Spatial.Quartic
