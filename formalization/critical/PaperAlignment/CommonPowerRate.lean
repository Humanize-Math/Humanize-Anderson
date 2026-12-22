import PaperAlignment.CommonPowerPrefix

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerRateTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Alarm.OffBall.Source Alarm.OffBall.Source.Arc
open Alarm.Mass.Force
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonPowerRateTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



variable {ε : ℝ}

theorem log_cost (p : ℕ) (he : 0 < ε) :
    Tendsto (fun u : ℝ => (1+Real.log u)^p*u^(-ε)) atTop (𝓝 0) := by
  let f (u : ℝ) := 1+Real.log u
  have ht : Tendsto f atTop atTop := tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑p:ℝ) ε he).comp ht).mul_const
    (Real.exp ε)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  simp only [Function.comp_apply,Real.rpow_natCast,f]
  rw [Real.rpow_def_of_pos hu,mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem upper_power (he : 0 < ε) {n : ℕ} (hm : 2 ≤ M) (hn : M < (n:ℝ)+1) :
    2*(n:ℝ)^(-ε) ≤ (2*(2:ℝ)^ε)*M^(-ε) := by
  have hM : 0 < M := by linarith only [hm]
  have hl := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < M/2)
    (show M/2 ≤ (n:ℝ) by linarith only [hm,hn]) (neg_nonpos.mpr he.le)
  refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Real.div_rpow hM.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
  ring

theorem power_rate (he : 0 < ε) (hγ : 0 < γ) (hC : 0 ≤ C) (hA : 0 ≤ A) (D : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {n : ℕ}, M < (n:ℝ)+1 →
      ∃ L : ℝ, 0 < L ∧ C*L^8*(2*(n:ℝ)^(-ε))*(D*Arc.Scale.price M 2)^2 +
        A*Real.exp (-(γ/2)*L) ≤ 1/(48*M) := by
  let K := 4/γ
  have hk : 0 < K := by unfold K; positivity
  let H := C*K^8*(2*(2:ℝ)^ε)*D^2
  have ht := (((log_cost 16 he).add ((log_cost 8 he).const_mul 2)).const_mul H).add
    (tendsto_inv_atTop_zero.const_mul A)
  simp only [mul_zero,add_zero] at ht
  filter_upwards [eventually_ge_atTop (2:ℝ),ht.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/48))] with M hm hu
  intro n hn
  have hm' : 1 ≤ M := by linarith only [hm]
  have hl := Real.log_nonneg hm'
  have hp := zero_lt_one.trans_le hm'
  let L := K*(1+Real.log M)
  have he' : Real.exp (-(γ/2)*L) ≤ M⁻¹^2 := by
    rw [show M⁻¹ = Real.exp (-(Real.log M)) by rw [Real.exp_neg,Real.exp_log hp],←Real.exp_nat_mul,Real.exp_le_exp]
    unfold L K
    push_cast
    rw [←mul_assoc,show -(γ/2)*(4/γ)= -2 by field_simp; ring]
    linarith
  refine ⟨L,by unfold L; positivity,?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (upper_power he hm hn) (by positivity : 0 ≤ C*L^8)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left he' hA)).trans ?_
  rw [show (1:ℝ)/(48*M) = 1/48/M by ring,le_div_iff₀ hp]
  refine le_trans (le_of_eq ?_) hu
  rw [mul_pow D,Arc.Scale.price_sq hm']
  unfold L H scalar
  push_cast
  field_simp
  ring

end Comparison
end Critical.Shield.Reset
