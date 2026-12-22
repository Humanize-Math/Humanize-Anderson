import Critical.MeterInverse
import Critical.Effective

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitLensHeatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


variable {G H : KineticMatrix} {ε : ℝ}

private theorem diff (hG : matrixCube G (1/8)) (hp : 0 ≤ ε)
    (h : ∀ i j, |G i j - H i j| ≤ ε) {t : ℝ} (ht : 0 < t) (k : Grid 4) :
    freeHeatSymbol t (matrixSymbol G k) - freeHeatSymbol t (matrixSymbol H k) ≤ 8*ε := by
  let x := matrixSymbol G k
  let y := matrixSymbol H k
  have hx : 0 < x := (matrixHeat G hG).pos k
  have he : 1 + frequency k ≤ 2*x := (matrixHeat G hG).lower k
  have hd : y - x ≤ 8*ε*x := by
    have hh := (abs_le.mp (matrixSymbol_change hp h k)).1
    change -(4*ε*frequency k) ≤ x-y at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_left he hp,hp]
  have hl : 1 - Real.exp (-(t*(y-x))) ≤ 8*ε*(t*x) := by
    nlinarith only [Real.add_one_le_exp (-(t*(y-x))),mul_le_mul_of_nonneg_left hd ht.le]
  have hh : t*x*Real.exp (-(t*x)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (t*x)]
  calc
    _ = (1-Real.exp (-(t*(y-x)))) * Real.exp (-(t*x)) := by
      change Real.exp (-t*x) - Real.exp (-t*y) = _
      rw [sub_mul,one_mul,← Real.exp_add,show -(t*(y-x)) + -(t*x) = -t*y by ring,neg_mul]
    _ ≤ 8*ε*(t*x)*Real.exp (-(t*x)) :=
      mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hh

theorem heat_norm (a : RealAxis.HeatSymbol) (s : ℝ) : ‖a.halfHeat s‖ ≤ 1 :=
  by unfold halfHeat; apply torusFourierMultiplier_norm_le

theorem heat_change (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hp : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (s : ℝ) :
    ‖(matrixHeat G hG).halfHeat s - (matrixHeat H hH).halfHeat s‖ ≤ 8*ε := by
  let t := time s/2
  have ht := half_pos (time_pos s)
  let d (k : Grid 4) : ℂ :=
    ↑(freeHeatSymbol t (matrixSymbol G k) - freeHeatSymbol t (matrixSymbol H k))
  have hd (k) : ‖d k‖ ≤ 8*ε := by
    unfold d
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_sub_le_iff.mpr ⟨diff hG hp h ht k,diff hH hp
      (fun i j => by rw [abs_sub_comm]; exact h i j) ht k⟩
  have he : 0 ≤ 8*ε := by positivity
  have hh : (matrixHeat G hG).halfHeat s - (matrixHeat H hH).halfHeat s =
      torusFourierMultiplier (L := 1) d he hd := by
    ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,halfHeat,
      halfHeat,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
      torusFourierMultiplier_repr,← sub_mul]
    unfold d
    rw [Complex.ofReal_sub]
    rfl
  rw [hh]
  exact torusFourierMultiplier_norm_le d he hd

end Critical.Shield.Method.Vary.Lens
