import PaperAlignment.CommonPrescribedHeat

/-! Factor out exactly the heat operator of the prescribed matrix.
The Laplacian convention omits the mass term in its exponent. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedSmoothingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8))
  (s : ℝ) {σ : ℝ} (hσ : 0 < σ) (hu : σ < 1/32)
local notation "a₀" => matrixHeat Gₐ hₐ
local notation "F" => RealAxis.HeatSymbol.F a₀ s

def weight (s σ : ℝ) (G : KineticMatrix) (k : Grid 4) :=
  σ * time s * matrixForm G (periodicFrequency 1 k)

include hₐ hσ in
theorem heat_bound (k : Grid 4) : ‖(Real.exp (-weight s σ Gₐ k) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff,
    neg_nonpos,weight]
  have hc : 0 ≤ squareSum (periodicFrequency 1 k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact mul_nonneg (mul_pos hσ (time_pos _)).le
    ((div_nonneg hc zero_le_two).trans (hₐ.elliptic _).1)

def smoothing : Operator := torusFourierMultiplier _ zero_le_one (heat_bound hₐ s hσ)

def liftWeight (k : Grid 4) (σ : ℝ) :=
  Real.exp (weight s σ Gₐ k) * (a₀).bridge s k

include hσ hu in
theorem lift_bound (k : Grid 4) : ‖(liftWeight hₐ s k σ : ℂ)‖ ≤ 4/time s := by
  let t := time s
  let x := (a₀).ω k
  have ht : 0 < t := time_pos s
  have hx : 0 < x := (a₀).pos k
  have hp := cutoffGreenSymbol_pos ht hx
  have hq := cutoffGreenSymbol_pos (show 0 < t/4 by positivity) hx
  have hh : cutoffGreenSymbol (t/4) x ≤ cutoffGreenSymbol t x := by
    unfold cutoffGreenSymbol
    apply div_le_div_of_nonneg_right _ hx.le
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  have he : Real.exp (weight s σ Gₐ k)*freeHeatSymbol (t/2) x ≤ freeHeatSymbol (t/4) x := by
    rw [freeHeatSymbol,freeHeatSymbol,← Real.exp_add,Real.exp_le_exp,weight]
    change σ*t*(matrixForm Gₐ (periodicFrequency 1 k)) + _ ≤ _
    have ht' : 0 < t := ht
    have hg : matrixForm Gₐ (periodicFrequency 1 k) = x-1 := by
      change _ = 1+matrixForm Gₐ (periodicFrequency 1 k) - 1
      ring
    rw [hg]
    linarith only [mul_nonneg (by linarith only [hu] : 0 ≤ 1/4-σ) (mul_pos ht' hx).le,
      mul_pos hσ ht']
  rw [Complex.norm_real,liftWeight,bridge,Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (freeHeatSymbol_pos _ _).le hp.le)),← mul_div_assoc]
  refine (div_le_div_of_nonneg_right he hp.le).trans
    ((div_le_div_of_nonneg_left (freeHeatSymbol_pos _ _).le hq hh).trans ?_)
  rw [show freeHeatSymbol (t/4) x / cutoffGreenSymbol (t/4) x = correctionSymbol (t/4) x by
    rw [div_eq_iff hq.ne',mul_comm,cutoffGreenSymbol_mul_correctionSymbol (by positivity) hx]]
  exact (correctionSymbol_le_inv_time (show 0 < t/4 by positivity) hx).trans_eq (by rw [inv_div])

def exterior : Operator :=
  torusFourierMultiplier _ (div_nonneg (by norm_num) (time_pos s).le) (lift_bound hₐ s hσ hu)

theorem exterior_norm : ‖exterior hₐ s hσ hu‖ ≤ 4/time s := torusFourierMultiplier_norm_le _ _ _

private theorem cancel (k : Grid 4) (σ : ℝ) :
    (Real.exp (-weight s σ Gₐ k):ℂ) * (liftWeight hₐ s k σ:ℂ) = ((a₀).bridge s k:ℂ) := by
  rw [liftWeight,← Complex.ofReal_mul,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem exterior_pair : smoothing hₐ s hσ * exterior hₐ s hσ hu = F ∧
    exterior hₐ s hσ hu * smoothing hₐ s hσ = F := by
  constructor
  · ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [ContinuousLinearMap.mul_apply,smoothing,torusFourierMultiplier_repr,exterior,
      torusFourierMultiplier_repr,RealAxis.HeatSymbol.F,torusFourierMultiplier_repr,← mul_assoc,cancel]
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.mul_apply,exterior,torusFourierMultiplier_repr,smoothing,
    torusFourierMultiplier_repr,RealAxis.HeatSymbol.F,torusFourierMultiplier_repr,
    ← mul_assoc,mul_comm _ (Real.exp _ : ℂ),cancel]

include hu in
theorem smooth_sandwich (V : Operator) :
    ‖F * V * F‖ ≤ (4/time s)^2 * ‖smoothing hₐ s hσ * V * smoothing hₐ s hσ‖ := by
  let S := smoothing hₐ s hσ
  let E := exterior hₐ s hσ hu
  have he : F*V*F = E * (S*V*S) * E := by
    obtain ⟨h₁,h₂⟩ := exterior_pair hₐ s hσ hu
    change S * E = _ at h₁
    change E * S = _ at h₂
    rw [← mul_assoc E _ S,← mul_assoc E S V,h₂,mul_assoc _ S E,h₁]
  rw [he]
  have hn := exterior_norm hₐ s hσ hu
  have hx : 0 ≤ 4/time s := (norm_nonneg _).trans hn
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) hn (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

#print axioms smooth_sandwich
end Critical.Shield.Prescribed
