import Critical.TransitTangentScalar
import Critical.MeterAffine

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentHeatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


open Trajectory.Body
variable {J K H : KineticMatrix} {θ d : ℝ} (s : ℝ)
local notation "t₀" => (time s/2)

def slopeSymbol (v : Trajectory.Body) (k : Grid 4) :=
  -(t₀*(matrixSymbol (G v) k - matrixSymbol 1 k))

theorem slope_bound (v : Trajectory.Body) (k : Grid 4) :
    |slopeSymbol s v k| ≤ 4*‖kinetic v‖*(t₀*frequency k) := by
  rw [slopeSymbol,abs_neg,abs_mul,abs_of_pos (half_pos (time_pos _)),mul_left_comm _ t₀]
  exact mul_le_mul_of_nonneg_left (matrixSymbol_change (norm_nonneg _) (cube v le_rfl) k)
    (half_pos (time_pos _)).le

private theorem low (h : matrixCube H (1/8)) (k : Grid 4) :
    t₀*frequency k ≤ 2*(t₀*matrixSymbol H k) := by
  have he : 1+frequency k ≤ 2*matrixSymbol H k := (matrixHeat H h).lower k
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) (half_pos (time_pos _)).le

def slopeD (H : KineticMatrix) (v : Trajectory.Body) (k : Grid 4) : ℂ :=
  ↑(slopeSymbol s v k*Real.exp (-(t₀*matrixSymbol H k)))

private theorem slopeD_bound (h : matrixCube H (1/8)) (v : Trajectory.Body) (k : Grid 4) :
    ‖slopeD s H v k‖ ≤ 8*‖kinetic v‖ := by
  rw [slopeD,Complex.norm_real,Real.norm_eq_abs]
  exact heat_velocity_bound (low s h k) (norm_nonneg _) (slope_bound s v k)

def heatJet (h : matrixCube H (1/8)) (v : Trajectory.Body) : Operator :=
  torusFourierMultiplier _ (by positivity) (slopeD_bound s h v)

private theorem deviation (hp : 0 ≤ d) (h : ∀ i j, |J i j-H i j| ≤ d) (k : Grid 4) :
    |t₀*matrixSymbol J k - t₀*matrixSymbol H k| ≤ 4*d*(t₀*frequency k) := by
  rw [← mul_sub,abs_mul,abs_of_pos (half_pos (time_pos _)),mul_left_comm _ t₀]
  exact mul_le_mul_of_nonneg_left (matrixSymbol_change hp h k) (half_pos (time_pos _)).le

theorem heat_motion (h : matrixCube H (1/8)) (a : matrixCube J (1/8))
    (b : matrixCube K (1/8)) (v : Trajectory.Body) (ht : θ ≠ 0)
    (hp : 0 ≤ d) (h₁ : ∀ i j, |J i j-H i j| ≤ d) (h₂ : ∀ i j, |K i j-H i j| ≤ d)
    (he : ∀ k, matrixSymbol J k - matrixSymbol K k =
        θ*(matrixSymbol (G v) k - matrixSymbol 1 k)) :
    ‖θ⁻¹ • ((matrixHeat J a).halfHeat s - (matrixHeat K b).halfHeat s) - heatJet s h v‖ ≤
      256*‖kinetic v‖*d := by
  let r (k : Grid 4) : ℂ :=
    ↑(θ⁻¹*(freeHeatSymbol t₀ (matrixSymbol J k) - freeHeatSymbol t₀ (matrixSymbol K k))) -
      slopeD s H v k
  have hd (k) : ‖r k‖ ≤ 256*‖kinetic v‖*d := by
    have hu : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h₃ : t₀*matrixSymbol K k - t₀*matrixSymbol J k = θ * slopeSymbol s v k := by
      unfold slopeSymbol
      linarith only [congrArg (fun x => t₀*x) (he k)]
    unfold r slopeD freeHeatSymbol
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,neg_mul,neg_mul]
    exact heat_slope (mul_nonneg (half_pos (time_pos _)).le hu) (low s a k) (low s b k)
      (low s h k) hp (deviation s hp h₁ k) (deviation s hp h₂ k) (norm_nonneg _) (slope_bound s v k)
      h₃ ht
  have hp' : 0 ≤ 256*‖kinetic v‖*d := by positivity
  have hh : θ⁻¹ • ((matrixHeat J a).halfHeat s - (matrixHeat K b).halfHeat s) -
      heatJet s h v = torusFourierMultiplier (L := 1) r hp' hd := by
    ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ← Complex.coe_smul,map_sub,map_smul,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,
      Pi.smul_apply,halfHeat,heatJet,torusFourierMultiplier_repr,
      smul_eq_mul,r,Complex.ofReal_mul,Complex.ofReal_sub,sub_mul,mul_assoc]
    rfl
  rw [hh]
  exact torusFourierMultiplier_norm_le r hp' hd

end Critical.Shield.Method.Vary.Lens
