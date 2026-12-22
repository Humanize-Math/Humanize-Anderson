import Critical.ShortHeated
import Critical.ContactSlice
import FixedMass.PhysicalNonlinearPointResmoothing

/-! Split the quarter heat into two ordinary heat operators and a
self-adjoint contraction. Both endpoint measures can now be taken to
be the isotropic heat probabilities. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)


def smoothingTime (w : ℝ) := w^2/16

include hw in
theorem smoothing_pos : 0 < smoothingTime w :=
  div_pos (sq_pos_of_pos hw) (by norm_num)

def leftover (w : ℝ) (z : Record.Box) (k : Grid 4) :=
  Real.exp (2*smoothingTime w*frequency k - w^2*(a z).ω k/4)

theorem leftover_norm (w : ℝ) (z : Record.Box) (k : Grid 4) :
    ‖(leftover w z k:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,leftover,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  have hl : 1 + frequency k ≤ 2*(a z).ω k := (a z).lower k
  unfold smoothingTime
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg w),sq_nonneg w]

def tailHeat (w : ℝ) (z : Record.Box) : UnitTorusOperator :=
  torusFourierMultiplier _ zero_le_one (leftover_norm w z)

theorem tailHeat_symm (w : ℝ) (z : Record.Box) (u v : UnitTorusL2) :
    ⟪tailHeat w z u,v⟫_ℂ = ⟪u,tailHeat w z v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (tailHeat w z u) v,← e.inner_map_map u (tailHeat w z v),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (tailHeat w z u) k,e v k⟫_ℂ = ⟪e u k,e (tailHeat w z v) k⟫_ℂ
  simp only [e,tailHeat,torusFourierMultiplier_repr,← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

def heatStep := torusFourierHeat (L := 1) (smoothingTime w) (smoothing_pos hw).le

theorem heatStep_twice (u : UnitTorusL2) :
    heatStep hw (heatStep hw (tailHeat w z u)) = quarter w z u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have he : torusHeatSymbol 1 (smoothingTime w) k =
      (Real.exp (-smoothingTime w*frequency k) : ℂ) := by
    rw [torusHeatSymbol,Complex.ofReal_exp]
    change Complex.exp _ = Complex.exp (↑(-smoothingTime w*squareSum (periodicFrequency 1 k)))
    push_cast
    rw [neg_mul]
  rw [heatStep,torusFourierHeat_repr,torusFourierHeat_repr,tailHeat,
    torusFourierMultiplier_repr,quarter,torusFourierMultiplier_repr,he,
    ← mul_assoc,← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,
    leftover,price,← Real.exp_neg,← Real.exp_add,← Real.exp_add]
  rw [show -smoothingTime w*frequency k + -smoothingTime w*frequency k +
    (2*smoothingTime w*frequency k - w^2*(a z).ω k/4) = -(w^2*(a z).ω k/4) by ring]

def probe (x : UnitTorus) := tailHeat w z (physicalHeatVector (smoothing_pos hw) x)

theorem probe_continuous : Continuous (probe hw z) :=
  (tailHeat w z).continuous.comp (continuous_physicalHeatVector _)

theorem probe_inner (f : UnitTorusL2) :
    ∀ᵐ x ∂(volume : Measure UnitTorus),
      ⟪probe hw z x,f⟫_ℂ = heatStep hw (tailHeat w z f) x := by
  filter_upwards [physicalHeat_apply_eventuallyEq_inner (smoothing_pos hw) (tailHeat w z f)] with x hx
  rw [probe,tailHeat_symm]
  exact hx.symm

end Critical.ShortTest.HeatVectors
