import Critical.AlarmMeanRelative

/-! Removing both heat factors inside the contraction. The L¹
costs apply to the physical marginal before any frequency testing. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 920000

theorem scalar_small :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r → (t/4)^2 * scalarTrace (t/4) ≤ 1 := by
  have hh : 1/(16*Real.pi^2) < 1 := by
    exact (div_lt_one (by positivity)).mpr (by nlinarith only [Real.two_le_pi])
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp
    (scalar_limit.eventually (gt_mem_nhds hh))
  refine ⟨r,hr,fun t ht hu => le_of_lt (h (show t/4 ∈ _ from ⟨?_,by exact div_pos ht (by norm_num)⟩))⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0 < t/4)]
  linarith only [hu,ht]

theorem stripped (a : RealAxis.HeatSymbol) (x : ℝ)
    (ht : (radiusTime x/4)^2 * scalarTrace (radiusTime x/4) ≤ 1)
    {f : Grid 4 → ℝ} {M : ℝ} (hm : 0 ≤ M) (h : ∀ k, fog x k * |f k| ≤ M)
    (s : Finset (Grid 4)) :
    (∑ k ∈ s, multiplier a x k * |f k|) ≤ 32*M/radiusTime x := by
  let t := radiusTime x
  have hp := pos x
  have hp' : 0 < t := hp
  have hb (k : Grid 4) : multiplier a x k ≤
      2*t * freeHeatSymbol (t/4) (massiveFrequency 1 k) * fog x k := by
    rw [multiplier,mul_assoc (2*t),freeHeatSymbol,freeHeatSymbol,fog,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have he : massiveFrequency 1 k = 1+frequency k := rfl
    unfold t
    linarith only [mul_le_mul_of_nonneg_left (a.lower k) hp.le,
      congrArg (radiusTime x * ·) he,hp]
  refine (le_trans (b := ∑ k ∈ s, 2*t*freeHeatSymbol (t/4) (massiveFrequency 1 k)*M)
    (Finset.sum_le_sum ?_) ?_)
  · intro k _
    refine (mul_le_mul_of_nonneg_right (hb k) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h k)
      (mul_nonneg (by positivity) (Real.exp_pos _).le)
  · rw [← Finset.sum_mul,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((heat_sum (by positivity : 0 < t/4) 1).sum_le_tsum s
        (fun _ _ => (Real.exp_pos _).le)) (by positivity)) hm).trans ?_
    change 2*t*scalarTrace (t/4)*M ≤ 32*M/t
    rw [le_div_iff₀ hp']
    have hh := mul_le_mul_of_nonneg_right ht hm
    change (t/4)^2*scalarTrace (t/4)*M ≤ 1*M at hh
    linarith only [hh]

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (V : Z → UnitTorusOperator)

def diagonalError (x b : ℝ) :=
  covariant μ V x - (b:ℂ) • diagonal x

def splitError (a : RealAxis.HeatSymbol) (x b : ℝ) :=
  connectedThird μ V x - ((b^2:ℝ):ℂ) • central a x

variable {V} (hm : Measurable (fun z => V z unitVector))
    {B : ℝ} (h : ∀ z, ‖V z‖ ≤ B)
include hm h

theorem diagonal_bound (x b : ℝ) (k : Grid 4) :
    fog x k * |second μ V k-b| ≤ volumeCost (diagonalError μ V x b) := by
  have hh := coeff_le (diagonalError μ V x b) k
  have he : coeff (diagonal x) k = (fog x k:ℂ) := coeff_diagonal _ _
  have hf : coeff (diagonalError μ V x b) k = ((fog x k*(second μ V k-b):ℝ):ℂ) := by
    change ⟪torusOperatorMode 1 k,covariant μ V x - (b:ℂ) • diagonal x⟫_ℂ = _
    rw [inner_sub_right,inner_smul_right,← coeff,← coeff,covariant_coeff μ hm h,he]
    push_cast
    ring
  rwa [hf,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos
    (show 0 < fog x k from Real.exp_pos _)] at hh

theorem central_bound (a : RealAxis.HeatSymbol) (x b : ℝ) (k : Grid 4) :
    fog x k * |component μ V k-b^2*wick a x k| ≤ volumeCost (splitError μ V a x b) := by
  have hh := coeff_le (splitError μ V a x b) k
  have hf : coeff (splitError μ V a x b) k =
      ((fog x k*(component μ V k-b^2*wick a x k):ℝ):ℂ) := by
    change ⟪torusOperatorMode 1 k,connectedThird μ V x -
      ((b^2:ℝ):ℂ) • central a x⟫_ℂ = _
    rw [inner_sub_right,inner_smul_right,← coeff,← coeff,connected_coeff μ hm h,central_coeff]
    push_cast
    ring
  rwa [hf,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos
    (show 0 < fog x k from Real.exp_pos _)] at hh

theorem crude_bound (x : ℝ) (k : Grid 4) :
    fog x k * |component μ V k| ≤ volumeCost (connectedThird μ V x) := by
  have hh := coeff_le (connectedThird μ V x) k
  rwa [connected_coeff μ hm h,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos
    (show 0 < fog x k from Real.exp_pos _)] at hh

theorem profile_bound (x : ℝ) :
    ProbabilityTheory.variance (Kernel.constant V) μ ≤ volumeCost (covariant μ V x) := by
  let X := Kernel.constant V
  have h₀ : Measurable X :=
    Complex.continuous_re.measurable.comp ((innerSL ℂ unitVector).measurable.comp hm)
  have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have hx : MemLp X 2 μ := by
    refine MemLp.of_bound h₀.aestronglyMeasurable B (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm unitVector _).trans
      (by rw [he,one_mul]; exact ((V z).le_opNorm _).trans (by rw [he,mul_one]; exact h z)))
  have hb := coeff_le (covariant μ V x) 0
  have ht : fog x 0 = 1 := by simp [fog,frequency,squareSum,periodicFrequency,gridPoint]
  rw [covariant_coeff μ hm h,ht,one_mul,Complex.norm_real,Real.norm_eq_abs] at hb
  refine le_trans ?_ ((le_abs_self _).trans hb)
  rw [variance_eq_integral h₀.aemeasurable]
  let m := ∫ z, X z ∂μ
  let f := fun z => V z unitVector - (m:ℂ) • unitVector
  have hi : MemLp (fun z => coeff (f z) 0) 2 μ := by
    refine MemLp.of_bound (((innerSL ℂ unitVector).measurable.comp (hm.sub
      (measurable_const (a := (m:ℂ) • unitVector)))).aestronglyMeasurable)
      (B+|m|) (.of_forall fun z => ?_)
    refine (norm_inner_le_norm unitVector (f z)).trans ?_
    rw [he,one_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact ((V z).le_opNorm _).trans (by rw [he,mul_one]; exact h z)
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,he,mul_one]
  refine integral_mono (hx.sub (memLp_const m)).integrable_sq
    hi.norm.integrable_sq (fun z => ?_)
  change (X z-m)^2 ≤ ‖coeff (f z) 0‖^2
  have hu : (coeff (f z) 0).re = X z-m := by
    unfold f coeff
    rw [inner_sub_right,inner_smul_right,show torusOperatorMode 1 0 = unitVector from rfl,
      inner_self_eq_norm_sq_to_K,he]
    simp only [one_pow,RCLike.ofReal_one,mul_one,Complex.sub_re,Complex.ofReal_re]
    rfl
  rw [← hu,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

end Critical.Shield.Alarm.Mass
