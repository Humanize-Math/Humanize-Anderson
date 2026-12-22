import Critical.TangentQuarticMaskBounds
import Critical.ContactEighthCost
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticPriceProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Alarm.OffBall.Source
variable {f c : ℝ}

theorem point_tail (hf : 0 < f) (hc : 0 < c) :
    ∀ᶠ M : ℝ in atTop, Real.exp (-(c*M*(roughThreshold f M 4)^2)) ≤ 1/M^110 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (110/(c*f^2)),
    eventually_ge_atTop (1:ℝ)] with M hl hM
  have hw : 0 < M := zero_lt_one.trans_le hM
  have hz : 0 ≤ Real.log M := Real.log_nonneg hM
  have ht := (div_le_iff₀' (by positivity)).mp hl
  have h₀ : (Real.log M)^2 ≤ (1+Real.log M)^8 :=
    (pow_le_pow_left₀ hz (le_add_of_nonneg_left zero_le_one) 2).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hz) (by decide))
  have he : M*(roughThreshold f M 4)^2 = f^2*(1+Real.log M)^8 :=
    finalRoughThreshold_normalization (strength := f) hw 4
  have hh : 110*Real.log M ≤ c*M*(roughThreshold f M 4)^2 := by
    rw [mul_assoc c,he,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ht hz).trans (by
      rw [mul_assoc (c*f^2),← sq]; exact mul_le_mul_of_nonneg_left h₀ (by positivity))
  refine (Real.exp_le_exp.mpr (neg_le_neg hh)).trans_eq ?_
  rw [Real.exp_neg,show (110:ℝ) = ((110:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_log hw,one_div]

def crossing (M σ : ℝ) := M^(-1/2+σ/2)

theorem crossing_lower (hM : 1 ≤ M) (hσ : 0 < σ) : 1/M ≤ crossing M σ := by
  rw [crossing,one_div,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)

theorem point_cost (hf : 0 < f) (hc : 0 < c) (hC : 0 ≤ C) (hσ : 0 < σ) :
    ∀ᶠ M : ℝ in atTop,
      (1+C)*roughThreshold f M 4 ≤ crossing M σ/8/2 ∧
      2*Real.exp (-(c*M*(roughThreshold f M 4)^2))*C^58 ≤ 1/M^51*(crossing M σ/8)^58 := by
  filter_upwards [point_tail hf hc,Real.tendsto_log_atTop.eventually
    (eventually_poly (half_pos hσ) 4 (16*(1+C)*f*2^4)),eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (2*C^58*8^58)] with M h hn hM hl hb
  have hm := zero_lt_one.trans_le hM
  have hu : 16*(1+C)*f*(1+Real.log M)^4 ≤ M^(σ/2) := by
    rw [Real.rpow_def_of_pos hm,mul_comm (Real.log M)]
    refine le_trans ?_ hn
    rw [mul_assoc _ ((2:ℝ)^4),←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4)
      (by positivity)
  constructor
  · rw [crossing,Real.rpow_add hm,roughThreshold]
    linarith only [mul_le_mul_of_nonneg_left hu
      (Real.rpow_pos_of_pos hm (-1/2)).le]
  calc
    _ ≤ 2*(1/M^110)*C^58 := by gcongr
    _ = (2*C^58*8^58)/M * (1/M^51*(1/M/8)^58) := by field_simp; ring
    _ ≤ 1/M^51*(1/M/8)^58 := mul_le_of_le_one_left (by positivity)
      ((div_le_iff₀ hm).mpr (by rwa [one_mul]))
    _ ≤ _ := by gcongr; exact crossing_lower hM hσ


end Critical.Shield.Spatial.Quartic
