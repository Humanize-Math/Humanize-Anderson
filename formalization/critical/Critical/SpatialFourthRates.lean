import Critical.SpatialFourthWindow

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthRatesProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


namespace Flexible
variable {θ : ℝ}

theorem peak_nonneg (o : Optic Z β) (q : Plan β) (ξ H θ M : ℝ) (hA : 0 ≤ A) :
    0 ≤ peakFactor o q ξ A H θ M :=
  mul_nonneg (mul_nonneg (by norm_num) (gain_nn o q.beta ξ))
    (mul_nonneg (initial_nn o q.beta hA ξ) (Real.exp_pos _).le)

theorem fourth_factored (o : Optic Z β) (q : Plan β) (ξ H : ℝ) (hθ : 0 < θ) (hA : 0 ≤ A) (hK : 0 ≤ K) {D : ℝ} (hd : 0 ≤ D) :
    ∀ᶠ M : ℝ in atTop, fourthPrice o q A K (peakFactor o q ξ A H θ M)*D ≤
      Real.exp (13*θ*M) := by
  have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    hθ)
  filter_upwards [he.eventually (eventually_ge_atTop (fourthPrice o q A K
    (peakFactor o q ξ A H θ 0)*D)),eventually_ge_atTop (0:ℝ)] with M h₁ h₂
  have hs : peakFactor o q ξ A H θ M = peakFactor o q ξ A H θ 0 * Real.exp (6*θ*M) := by
    unfold peakFactor
    rw [mul_zero,zero_add,Real.exp_add]
    ring
  have hp : 0 ≤ peakFactor o q ξ A H θ 0 :=
    mul_nonneg (mul_nonneg (by norm_num) (gain_nn o q.beta ξ))
      (mul_nonneg (initial_nn o q.beta hA ξ) (Real.exp_pos _).le)
  rw [hs]
  refine (mul_le_mul_of_nonneg_right
    (priceScale o q hA hK hp (Real.one_le_exp_iff.mpr (by positivity))) hd).trans ?_
  rw [mul_right_comm _ _ D]
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans_eq ?_
  change Real.exp (θ*M)*_ = _
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring



theorem blurred_cost (o : Optic Z β) (q : Plan β) (ξ A H : ℝ) (hθ : 0 < θ) :
    ∀ᶠ M : ℝ in atTop, ∀ {n}, 0 < n → n ≤ M →
      64*smoothing*n^2 * (Real.exp (o.ξ*(1+2*Real.pi))*peakFactor o q ξ A H θ M) ≤
        Real.exp (13*θ*M) := by
  let D := 64*smoothing*θ⁻¹^2*(Real.exp (o.ξ*(1+2*Real.pi))*peakFactor o q ξ A H θ 0)
  have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hθ)
  filter_upwards [he.eventually (eventually_ge_atTop D)] with M hD
  intro n hn hₙ
  have hm := hn.trans_le hₙ
  have hv : θ*n ≤ Real.exp (θ*M) := (mul_le_mul_of_nonneg_left hₙ hθ.le).trans
    (by linarith only [Real.add_one_le_exp (θ*M)])
  have hu : n ≤ θ⁻¹ * Real.exp (θ*M) := (le_inv_mul_iff₀ hθ).mpr hv
  have h₀ : n^2 ≤ θ⁻¹^2 * Real.exp (2*θ*M) := by
    rw [mul_assoc,two_mul,Real.exp_add,← sq,← mul_pow]
    exact pow_le_pow_left₀ hn.le hu 2
  have hs : peakFactor o q ξ A H θ M =
      peakFactor o q ξ A H θ 0 * Real.exp (6*θ*M) := by
    unfold peakFactor
    rw [mul_zero,zero_add,Real.exp_add]
    ring
  by_cases h : 0 ≤ peakFactor o q ξ A H θ M
  · have := smoothing_nn
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (by positivity))
      (mul_nonneg (Real.exp_pos _).le h)).trans ?_
    rw [hs]
    refine le_trans (b := D*Real.exp (2*θ*M)*Real.exp (6*θ*M)) (le_of_eq (by unfold D; ring)) ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans ?_
    change Real.exp (θ*M)*_*_ ≤ _
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_nonneg hθ.le hm.le]
  · have := smoothing_nn
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (le_of_not_ge h))).trans
      (Real.exp_pos _).le

end Flexible
end Critical.Shield.Spatial
