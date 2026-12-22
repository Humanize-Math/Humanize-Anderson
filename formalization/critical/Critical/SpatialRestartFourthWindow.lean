import Critical.SpatialRestartFourthRate

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem growth_budget (hm : 1 ≤ M) (hσ : 0 < σ) (hm' : 2 ≤ M^σ)
    (hd : 0 ≤ d) (hu : d ≤ M^(-(1:ℝ)))
    (hc : D ≤ M^(9*σ)) :
    D*(d^4 + M^(-2+5*σ)) ≤ (M^(-1+8*σ))^2 := by
  have hp := zero_lt_one.trans_le hm
  have hh : d^4 ≤ M^(-2+5*σ) := by
    refine (pow_le_pow_left₀ hd hu 4).trans ?_
    rw [←Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num; linarith)
  have he : d^4 + M^(-2+5*σ) ≤ M^σ*M^(-2+5*σ) := by
    exact (add_le_add hh le_rfl).trans ((two_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right hm' (by positivity)))
  refine (mul_le_mul hc he (by positivity) (by positivity)).trans ?_
  rw [←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_mul_natCast hp.le]
  apply Real.rpow_le_rpow_of_exponent_le hm
  push_cast
  linarith

theorem heat_price (hβ : 0 < β) (hσ : 0 < σ) :
    ∀ᶠ M : ℝ in atTop, ∀ {t : ℝ}, t ≤ -β*M → 3*Real.exp t^2 ≤ M^(-1+8*σ) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) β hβ).const_mul 3
  rw [mul_zero] at hh
  filter_upwards [eventually_ge_atTop (1:ℝ),hh.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with M hm hi
  intro t ht
  change 3*(M^(1:ℝ)*Real.exp (-β*M)) ≤ 1 at hi
  have hp := zero_lt_one.trans_le hm
  have ht' : t ≤ 0 := ht.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hm (by linarith : -(1:ℝ) ≤ -1+8*σ))
  rw [Real.rpow_neg hp.le,Real.rpow_one,←one_div,le_div_iff₀ hp]
  rw [Real.rpow_one] at hi
  have he := (pow_le_of_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr ht') (by decide : (2:ℕ) ≠ 0)).trans (Real.exp_le_exp.mpr ht)
  linarith only [mul_le_mul_of_nonneg_right he hp.le,hi]

end Critical.Shield.Spatial.Quartic
