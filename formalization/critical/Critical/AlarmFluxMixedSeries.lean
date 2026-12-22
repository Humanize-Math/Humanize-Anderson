import Critical.AlarmFluxPairing

/-! The two possible insertions at a marked pair have multiplicities
two and two. The error is measured before removing the smoothing,
in physical L¹ on the relative torus. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {V U : Z → UnitTorusOperator}


def paired (a : RealAxis.HeatSymbol) (x : ℝ) (k : Grid 4) :=
  2*Mass.link a x k + 2*Mass.link a x 0

def shapeKernel (a : RealAxis.HeatSymbol) (x : ℝ) : UnitTorusL2 :=
  (2:ℂ) • Mass.green a (radiusTime x) (Mass.diagonal x) +
    ((2*Mass.link a x 0:ℝ):ℂ) • Mass.diagonal x

theorem shapeKernel_coeff (a : RealAxis.HeatSymbol) (x : ℝ) (k : Grid 4) :
    coeff (shapeKernel a x) k = ((fog x k * paired a x k:ℝ):ℂ) := by
  have hd : (torusOperatorFourierBasis 1).repr (Mass.diagonal x) k = (fog x k:ℂ) :=
    (coeff_eq _ _).symm.trans (coeff_diagonal _ _)
  rw [coeff_eq,shapeKernel,map_add,map_smul,map_smul,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_smul,
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,green_repr a (pos x),hd]
  simp only [paired,Mass.link,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat]
  ring

theorem paired_sum (a : RealAxis.HeatSymbol) (x b : ℝ) :
    HasSum (fun k => Mass.multiplier a x k * (b * paired a x k))
      (b * (2*Mass.edge a x + 2*Mass.edge₀ a x)) := by
  have hh : Summable (fun k => Mass.multiplier a x k * Mass.link a x k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (multiplier_pos a x k).le
      (cutoffGreenSymbol_pos (pos x) (a.pos k)).le) ?_ ((multiplier_sum a x).mul_right
        (radiusTime x))
    exact fun k => mul_le_mul_of_nonneg_left (cutoffGreenSymbol_le_time (a.pos k))
      (multiplier_pos a x k).le
  have hi := (multiplier_sum a x).mul_right (Mass.link a x 0)
  apply (((hh.hasSum.mul_left 2).add (hi.hasSum.mul_left 2)).mul_left b).congr_fun
  intro k
  unfold paired
  ring

def crossColumn (μ : Measure Z) (V U : Z → UnitTorusOperator) (x : ℝ) :=
  covariant μ (V+U) x - covariant μ V x - covariant μ U x

def crossCoeff (μ : Measure Z) (V U : Z → UnitTorusOperator) (k : Grid 4) :=
  Mass.second μ (V+U) k - Mass.second μ V k - Mass.second μ U k

def crossResidual (μ : Measure Z) (V U : Z → UnitTorusOperator)
    (a : RealAxis.HeatSymbol) (x b : ℝ) :=
  crossColumn μ V U x - (b:ℂ) • shapeKernel a x

variable (μ : Measure Z) [IsProbabilityMeasure μ]

theorem cross_bound (h : SymField V) (g : SymField U)
    (a : RealAxis.HeatSymbol) (x b : ℝ) (k : Grid 4) :
    fog x k * |crossCoeff μ V U k - b * paired a x k| ≤
      volumeCost (crossResidual μ V U a x b) := by
  obtain ⟨A,_,ha⟩ := h.bound
  obtain ⟨B,_,hb⟩ := g.bound
  obtain ⟨C,_,hc⟩ := (h.add g).bound
  have hh := coeff_le (crossResidual μ V U a x b) k
  have hf : coeff (crossResidual μ V U a x b) k =
      ((fog x k*(crossCoeff μ V U k - b*paired a x k):ℝ):ℂ) := by
    change ⟪torusOperatorMode 1 k,covariant μ (V+U) x - covariant μ V x -
      covariant μ U x - (b:ℂ) • shapeKernel a x⟫_ℂ = _
    rw [inner_sub_right,inner_sub_right,inner_sub_right,inner_smul_right,
      ← Mass.coeff,← Mass.coeff,← Mass.coeff,← Mass.coeff,covariant_coeff μ (h.add g).meas hc,
      covariant_coeff μ h.meas ha,covariant_coeff μ g.meas hb,shapeKernel_coeff,crossCoeff]
    push_cast
    ring
  rwa [hf,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos
    (show 0 < fog x k from Real.exp_pos _)] at hh

theorem cross_sum (h : SymField V) (g : SymField U) (a : RealAxis.HeatSymbol) (x : ℝ) :
    HasSum (fun k => Mass.multiplier a x k * crossCoeff μ V U k)
      (crossedMass μ V U a x) := by
  obtain ⟨A,hA,ha⟩ := h.bound
  obtain ⟨B,hB,hb⟩ := g.bound
  obtain ⟨C,hC,hc⟩ := (h.add g).bound
  apply (((second_sum μ a x (h.add g).meas hC hc).sub (second_sum μ a x h.meas hA ha)).sub
    (second_sum μ a x g.meas hB hb)).congr_fun
  intro k
  unfold crossCoeff
  ring

theorem cross_price (h : SymField V) (g : SymField U)
    (a : RealAxis.HeatSymbol) (x b : ℝ)
    (ht : (radiusTime x/4)^2 * scalarTrace (radiusTime x/4) ≤ 1) :
    |crossedMass μ V U a x - b * (2*Mass.edge a x + 2*Mass.edge₀ a x)| ≤
      32*volumeCost (crossResidual μ V U a x b)/radiusTime x := by
  apply le_of_tendsto ((cross_sum μ h g a x).sub (paired_sum a x b)).abs
  filter_upwards with s
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [← mul_sub,abs_mul,abs_of_pos (multiplier_pos a x _)]
  exact stripped a x ht (volumeCost_pos _) (cross_bound μ h g a x b) s

end Critical.Shield.Alarm.OffBall.Source.Mark

