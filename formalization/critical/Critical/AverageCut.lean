import Critical.DecayWeight

/-! A concrete intermediate restriction for the local resolvent.
Its transition annulus is inside the polynomial approximation cube. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
open scoped ContinuousMap

def cutoff (z : UnitTorus) (r : ℝ) : C(UnitTorus, ℝ) where
  toFun x := min 1 (max 0 ((2*r - dist x z)/r))
  continuous_toFun := continuous_const.min (continuous_const.max
    ((continuous_const.sub (continuous_id.dist continuous_const)).div_const _))

theorem cutoff_range (z : UnitTorus) (r : ℝ) (x : UnitTorus) :
    cutoff z r x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem cutoff_on (z : UnitTorus) {r : ℝ} (hr : 0 < r) (x : UnitTorus) (hx : dist x z < r) :
    cutoff z r x = 1 :=
  min_eq_left (le_trans ((one_le_div hr).mpr (by linarith only [hx] : r ≤ 2*r - dist x z)) (le_max_right _ _))

theorem cutoff_off (z : UnitTorus) {r : ℝ} (hr : 0 < r) (x : UnitTorus) (hx : 2*r < dist x z) :
    cutoff z r x = 0 := by
  change min 1 (max 0 ((2*r-dist x z)/r)) = 0
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) hr.le),
    min_eq_right zero_le_one]

def restrict (z : UnitTorus) (r : ℝ) := Screen.multiplication (cutoff z r)

theorem acts (z : UnitTorus) (r : ℝ) (u : UnitTorusL2) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), restrict z r u x = (cutoff z r x:ℂ)*u x :=
  torusMultiplication_coe
    ⟨fun x => (cutoff z r x:ℂ),Complex.continuous_ofReal.comp (cutoff z r).continuous⟩ u

theorem support (z : UnitTorus) {r : ℝ} (hr : 0 < r) :
    Cube.Restricts (restrict z r) z (2*r) := by
  refine ⟨(Screen.multiplication_mask (cutoff z r) (cutoff_range z r)).norm_le,fun u => ?_⟩
  filter_upwards [acts z r u] with x hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg (cutoff_range z r x).1]
  refine ⟨mul_le_of_le_one_left (norm_nonneg _) (cutoff_range z r x).2,fun h => ?_⟩
  rw [cutoff_off z hr x h,Complex.ofReal_zero,zero_mul]

theorem interior (z : UnitTorus) {r : ℝ} (hr : 0 < r) :
    Decay.Interior (restrict z r) z r := by
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [one_mul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [acts z r u,Lp.coeFn_sub u (restrict z r u)] with x he hh
    rw [hh,Pi.sub_apply,he,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (cutoff_range z r x).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (cutoff_range z r x).1)
  · intro u
    filter_upwards [acts z r u] with x he
    intro hx
    rw [he,cutoff_on z hr x hx,Complex.ofReal_one,one_mul]

end Critical.LocalAverage
