import PaperAlignment.CommonPrescribedSmoothing
import Critical.MeterPoint

/-! The kernel used to read the tangent in the prescribed metric.
A short ordinary heat evolution is factored from each end solely
to obtain a pointwise kernel. The remaining factors retain the
prescribed anisotropy and the exact inverse short Green symbols. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiIsoFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8))
  (s : ℝ) {σ : ℝ} (hσ : 0 < σ) (hu : σ < 1/32)
local notation "a₀" => matrixHeat Gₐ hₐ
open Method.Vary
namespace PointKernel

def timeAux (s σ : ℝ) := σ * time s / 4

include hσ in
theorem pos : 0 < timeAux s σ := div_pos (mul_pos hσ (time_pos s)) (by norm_num)

def symbol (k : Grid 4) (σ : ℝ) :=
  Real.exp (timeAux s σ * frequency k - weight s σ Gₐ k) /
    cutoffGreenSymbol (time s) ((a₀).ω k)

include hσ hu in
theorem symbol_bound (k : Grid 4) :
    ‖(symbol hₐ s k σ:ℂ)‖ ≤ Real.exp (timeAux s σ) * (timeAux s σ)⁻¹ := by
  let t := time s
  let u := timeAux s σ
  let x := (a₀).ω k
  have ht : 0 < t := time_pos s
  have hx : 0 < x := (a₀).pos k
  have hu' : 0 < u := pos s hσ
  have hp := cutoffGreenSymbol_pos ht hx
  have hq := cutoffGreenSymbol_pos hu' hx
  have hv : u ≤ t := by
    change σ*t/4 ≤ t
    linarith only [mul_le_mul_of_nonneg_right hu.le ht.le,ht]
  have hh : cutoffGreenSymbol u x ≤ cutoffGreenSymbol t x := by
    unfold cutoffGreenSymbol
    apply div_le_div_of_nonneg_right _ hx.le
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  have he : Real.exp (u * frequency k - weight s σ Gₐ k) ≤ Real.exp u * freeHeatSymbol u x := by
    rw [freeHeatSymbol,← Real.exp_add,Real.exp_le_exp]
    have hg : frequency k / 2 ≤ matrixForm Gₐ (periodicFrequency 1 k) := (hₐ.elliptic _).1
    have hg' : 0 ≤ matrixForm Gₐ (periodicFrequency 1 k) :=
      (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two).trans hg
    have hw : weight s σ Gₐ k = 4*u*(x-1) := by
      change σ*t*matrixForm Gₐ (periodicFrequency 1 k) =
        4*(σ*t/4)*(1+matrixForm Gₐ (periodicFrequency 1 k)-1)
      ring
    have hf : frequency k ≤ 3*(x-1) := by
      change _ ≤ 3*(1+matrixForm Gₐ (periodicFrequency 1 k)-1)
      linarith only [hg,hg']
    rw [hw]
    linarith only [mul_le_mul_of_nonneg_left hf hu'.le]
  rw [Complex.norm_real,symbol,Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hp.le)]
  refine (div_le_div_of_nonneg_right he hp.le).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (div_le_div_of_nonneg_left (freeHeatSymbol_pos _ _).le hq hh).trans ?_
  rw [show freeHeatSymbol u x / cutoffGreenSymbol u x = correctionSymbol u x by
    rw [div_eq_iff hq.ne',mul_comm,cutoffGreenSymbol_mul_correctionSymbol hu' hx]]
  exact correctionSymbol_le_inv_time hu' hx

def left : Operator :=
  torusFourierMultiplier _ (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (pos s hσ).le))
    (symbol_bound hₐ s hσ hu)

private theorem cancel (k : Grid 4) :
    torusHeatSymbol 1 (timeAux s σ) k * (symbol hₐ s k σ:ℂ) *
      (cutoffGreenSymbol (time s) ((a₀).ω k):ℂ) =
    (Real.exp (-weight s σ Gₐ k):ℂ) := by
  rw [mul_assoc,← Complex.ofReal_mul,symbol,
    div_mul_cancel₀ _ (cutoffGreenSymbol_pos (time_pos s) ((a₀).pos k)).ne',
    torusHeatSymbol,Complex.ofReal_exp,Complex.ofReal_exp]
  change Complex.exp (-((↑(timeAux s σ*frequency k) : ℂ))) * _ = _
  rw [← Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_neg]
  congr 1
  ring

local notation "K" => RealAxis.HeatSymbol.shortGreen a₀ s
local notation "S" => smoothing hₐ s hσ
local notation "H" => torusFourierHeat (L:=1) _ (le_of_lt (pos s hσ))
local notation "F" => left hₐ s hσ hu

theorem split : F * H * K = S ∧ K * H * F = S := by
  constructor
  · ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [ContinuousLinearMap.mul_apply,torusFourierHeat_repr,left,
      torusFourierMultiplier_repr,shortGreen,smoothing]
    rw [← cancel hₐ s (σ:=σ)]
    ring
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [ContinuousLinearMap.mul_apply,torusFourierHeat_repr,left,
    torusFourierMultiplier_repr,shortGreen,smoothing]

  rw [← cancel hₐ s (σ:=σ)]
  ring

def core (A : Operator) := F * A * F

private theorem actionBound {t : ℝ} (ht : 0 < t) (T : Operator) :
    let B : Operator := torusFourierHeat t ht.le
    ‖B * T * B‖ ≤ Real.sqrt (Gauge.Shot.energy ht T) := by
  intro B
  have hn : 0 ≤ Gauge.Shot.energy ht T := integral_nonneg fun _ => sq_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt hn]
  exact Gauge.Shot.action ht T f

theorem domination (A : Operator) :
    ‖S * A * S‖^2 ≤ (time s)^4 * Gauge.Shot.energy (pos s hσ) (core hₐ s hσ hu A) := by
  let T := core hₐ s hσ hu A
  have he : S * A * S = K * (H * T * H) * K := by
    calc
      _ = K * H * F * A * (F * H * K) := by
        rw [(split hₐ s hσ hu).1,(split hₐ s hσ hu).2]
      _ = _ := by unfold T core; simp only [mul_assoc]
  have hk : ‖K‖ ≤ time s := torusFourierMultiplier_norm_le _ _ _
  have hn : 0 ≤ Gauge.Shot.energy (pos s hσ) T :=
    integral_nonneg fun _ => sq_nonneg _
  have hb := actionBound (pos s hσ) T
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le _ _).trans
    (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hk hb (norm_nonneg _) (time_pos s).le))
      hk (norm_nonneg _) (by have := time_pos s; positivity))) 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hn]
  ring

#print axioms domination
end PointKernel
end Critical.Shield.Prescribed
