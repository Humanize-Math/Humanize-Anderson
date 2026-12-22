import PaperAlignment.WaveMixedRows

/-! Pairing two localized sources, by transferring a radial exponential
weight between disjoint balls. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveMixedWeightsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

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

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

variable {H c : ℝ}


variable {w κ R : ℝ} {x₀ z₀₀ : UnitTorus} {f g : UnitTorusL2}

theorem mixed_left (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (hf : Inside f x₀ (R*w)) :
    ‖Decay.weight (-Decay.radial x₀ w κ) f‖ ≤ Real.exp (κ*(1+2*Real.pi*R))*‖f‖ := by
  apply norm_exponentialWeight_source_le _ _ f hf
  intro t ht
  change dist t x₀ ≤ R*w at ht
  simp only [Decay.radial,neg_neg]
  refine (screeningDistanceWeight_bounds x₀ t hw hu hk.le).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*Real.pi)) w)
    (by positivity : 0 ≤ κ/w)).trans_eq ?_
  field_simp
  ring

theorem mixed_right (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (hg : Inside g z₀ (R*w)) :
    ‖Decay.weight (Decay.radial x₀ w κ) g‖ ≤
      Real.exp (-(2*κ/3)*(dist x₀ z₀/w-R))*‖g‖ := by
  apply norm_exponentialWeight_source_le _ _ g hg
  intro t ht
  have he : dist x₀ z₀ - R*w ≤ dist t x₀ := by
    change dist t z₀ ≤ R*w at ht
    rw [dist_comm t x₀]
    linarith only [ht,dist_triangle x₀ t z₀]
  simp only [Decay.radial,ContinuousMap.neg_apply,neg_mul]
  apply neg_le_neg
  refine le_trans ?_ (screeningDistanceWeight_bounds x₀ t hw hu hk.le).1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity : 0 ≤ κ/w))
  field_simp
  ring

theorem mixed_pair (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ) (hM : 0 ≤ M)
    (hR : R = dist x₀ z₀/w/32) (hf : Inside f x₀ (R*w)) (hg : Inside g z₀ (R*w))
    {U : UnitTorusOperator}
    (h : ∀ u, ‖Decay.weight (Decay.radial x₀ w κ) (U u)‖ ≤
        M * ‖Decay.weight (Decay.radial x₀ w κ) u‖) :
    ‖⟪f,U g⟫_ℂ‖ ≤ M*Real.exp κ*Real.exp (-(κ*R))*‖f‖*‖g‖ := by
  have hl := mixed_left hw hu hk hf
  have hr := mixed_right (x₀:=x₀) hw hu hk hg
  have he := (inner_weight (Decay.radial x₀ w κ) f (U g)).trans
    (mul_le_mul hl ((h g).trans (mul_le_mul_of_nonneg_left hr hM)) (norm_nonneg _) (by positivity))
  have hd : 0 ≤ R := by rw [hR]; positivity
  have hh : κ*(1+2*Real.pi*R)+ -(2*κ/3)*(dist x₀ z₀/w-R) ≤ κ + -(κ*R) := by
    rw [show dist x₀ z₀/w = 32*R by linarith only [hR]]
    linarith only [mul_nonneg hk.le hd,
      mul_le_mul_of_nonneg_right Real.pi_le_four (mul_nonneg hk.le hd)]
  refine he.trans ?_
  have h₀ := Real.exp_le_exp.mpr hh
  rw [Real.exp_add,Real.exp_add] at h₀
  convert mul_le_mul_of_nonneg_right h₀
    (mul_nonneg (mul_nonneg hM (norm_nonneg f)) (norm_nonneg g)) using 1 <;> ring

end Comparison
end Critical.Shield.Reset
