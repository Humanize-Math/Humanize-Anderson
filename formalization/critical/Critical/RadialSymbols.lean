import Critical.RadialJoint
import Critical.RadialDecision

/-! Uniform comparison of screened kinetic energies and Green
operators under a change of the four-dimensional kinetic matrix. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000


variable {t ε x y : ℝ} {G H : KineticMatrix}

private theorem decreasing (_ht : 0 < t) (hx : 0 < x) (hxy : x ≤ y) :
    cutoffGreenSymbol t y ≤ cutoffGreenSymbol t x := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*x))
    (Real.exp_pos (-t*x)).le
  rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero] at he
  have hf := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t*y - -t*x))
    (Real.exp_pos (-t*x)).le
  rw [← Real.exp_add,sub_add_cancel] at hf
  rw [cutoffGreenSymbol,cutoffGreenSymbol,div_le_div_iff₀ (hx.trans_le hxy) hx,
    freeHeatSymbol,freeHeatSymbol]
  simp only [neg_mul] at hf ⊢
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_left hf hx.le]

private theorem increasing (ht : 0 < t) (hx : 0 < x) (hxy : x ≤ y) :
    x + correctionSymbol t x ≤ y + correctionSymbol t y := by
  apply le_of_mul_le_mul_left _ (cutoffGreenSymbol_pos ht (hx.trans_le hxy))
  rw [cutoffGreenSymbol_mul_regularized ht (hx.trans_le hxy)]
  exact (mul_le_mul_of_nonneg_right (decreasing ht hx hxy)
    (add_nonneg hx.le (correctionSymbol_pos ht hx).le)).trans_eq
      (cutoffGreenSymbol_mul_regularized ht hx)

theorem symbol_le (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (k : Grid 4) :
    matrixSymbol G k + correctionSymbol t (matrixSymbol G k) ≤
      (1+8*ε)*(matrixSymbol H k + correctionSymbol t (matrixSymbol H k)) := by
  have hx : 0 < matrixSymbol G k := (matrixHeat G hG).pos _
  have hy : 0 < matrixSymbol H k := (matrixHeat H hH).pos _
  have hz := correctionSymbol_pos ht hy
  rcases le_total (matrixSymbol G k) (matrixSymbol H k) with hh|hh
  · exact (increasing ht hx hh).trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  have hb := (abs_le.mp (hH.bound (by norm_num) k)).1
  change _ ≤ matrixSymbol H k - (1+frequency k) at hb
  have hi : frequency k ≤ 2*matrixSymbol H k := by linarith only [hb]
  linarith only [Screen.corr_antitone ht hy hh,(abs_le.mp (matrixSymbol_change he h k)).2,
    mul_le_mul_of_nonneg_left hi he,mul_nonneg he hz.le]

private theorem green_one (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (k : Grid 4) :
    cutoffGreenSymbol t (matrixSymbol H k) - cutoffGreenSymbol t (matrixSymbol G k) ≤
      8*ε*t := by
  have hx : 0 < matrixSymbol G k := (matrixHeat G hG).pos _
  have hy : 0 < matrixSymbol H k := (matrixHeat H hH).pos _
  have hs := mul_le_mul_of_nonneg_left (symbol_le hG hH ht he h k)
    (cutoffGreenSymbol_pos ht hy).le
  rw [mul_left_comm _ (1+8*ε) _,cutoffGreenSymbol_mul_regularized ht hy,mul_one] at hs
  have hh := mul_le_mul_of_nonneg_left hs (cutoffGreenSymbol_pos ht hx).le
  rw [mul_left_comm,cutoffGreenSymbol_mul_regularized ht hx] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (cutoffGreenSymbol_le_time (τ := t) hx) he]

theorem green_le (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) :
    ‖green (matrixHeat G hG) t - green (matrixHeat H hH) t‖ ≤ 8*ε*t := by
  let m (k : Grid 4) : ℂ := ↑(cutoffGreenSymbol t (matrixSymbol G k) -
    cutoffGreenSymbol t (matrixSymbol H k))
  have hc : 0 ≤ 8*ε*t := by positivity
  have hm (k) : ‖m k‖ ≤ 8*ε*t := by
    unfold m
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_sub_le_iff.mpr ⟨green_one hH hG ht he (fun i j => by
      rw [abs_sub_comm]; exact h i j) k,green_one hG hH ht he h k⟩
  have h₀ : green (matrixHeat G hG) t - green (matrixHeat H hH) t =
      torusFourierMultiplier m hc hm := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
      torusFourierMultiplier_repr,green_repr _ ht,m,Complex.ofReal_sub,sub_mul]
    rfl
  rw [h₀]
  exact torusFourierMultiplier_norm_le m hc hm


end Critical.Shield.VaryMatrix
