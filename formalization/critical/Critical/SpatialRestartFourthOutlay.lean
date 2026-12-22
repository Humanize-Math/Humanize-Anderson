import Critical.SpatialRestartFourthWindow

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticOutlayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem outlay_bound (hm : 132000000 ≤ M) (hσ : 0 < σ) (hu : σ ≤ 1/100)
    (hD : 0 ≤ D) (hc : D ≤ M^(9*σ)) (hn : (n:ℝ) ≤ 3*M) :
    1+outlayFee D (M^(-1+8*σ)) n ≤ M^5 * Real.exp (198000000*M^(8*σ)) := by
  have hp : 0 < M := by linarith
  have h₁ : 1 ≤ M := by linarith
  have h₂ : D ≤ M := hc.trans
    ((Real.rpow_le_rpow_of_exponent_le h₁ (by linarith : 9*σ ≤ 1)).trans_eq (Real.rpow_one _))
  have h₃ : (M^(-1+8*σ))⁻¹ ≤ M := by
    rw [←Real.rpow_neg hp.le]
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith : -(-1+8*σ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have he : 33000000*(1+n)*D/M^(-1+8*σ) ≤ M^4 := by
    rw [div_eq_mul_inv]
    have hl : (33000000:ℝ) ≤ M/4 := by linarith
    have hr : 1+(n:ℝ) ≤ 4*M := by linarith
    refine le_trans (b:=M/4*(4*M)*M*M) ?_ (by apply le_of_eq; ring)
    gcongr
  have hh : 66000000*M^(-1+8*σ)*n ≤ 198000000*M^(8*σ) := by
    refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 66000000*M^(-1+8*σ))).trans_eq ?_
    have heq : M^(-1+8*σ) * M = M^(8*σ) := by
      rw [←Real.rpow_add_one hp.ne',show -1+8*σ+1=8*σ by ring]
    rw [←heq]
    ring
  have hn' := mul_le_mul he (Real.exp_le_exp.mpr hh) (Real.exp_pos _).le (by positivity)
  have h₄ : 1 ≤ Real.exp (198000000*M^(8*σ)) := Real.one_le_exp_iff.mpr (by positivity)
  have h₅ : 1+M^4 ≤ M^5 := by
    rw [pow_succ]
    linarith only [one_le_pow₀ h₁ (n:=4),
      mul_le_mul_of_nonneg_left (show 2 ≤ M by linarith) (by positivity : 0 ≤ M^4)]
  refine (add_le_add h₄ hn').trans ?_
  rw [←one_add_mul]
  exact mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le

end Critical.Shield.Spatial.Quartic
