import Critical.JointCellMoment
import Critical.JointOffVelocityBound

/-! Polynomial majorants for resmoothing and for the two contracted
spatial indices. The reference length is the left endpoint radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


def weight (w : ℝ) (x y : UnitTorus) := physicalNonlinearWeight w (dist x y)

theorem weight_pos (hw : 0 < w) (x y : UnitTorus) : 0 < weight w x y := by
  unfold weight physicalNonlinearWeight
  positivity

theorem weight_cont (hw : 0 < w) :
    Continuous (uncurry (weight w)) := continuous_physicalNonlinearWeight_dist hw

theorem weight_comp {Y : Type} [TopologicalSpace Y] {f g : Y → UnitTorus}
    (hw : 0 < w) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => weight w (f z) (g z)) := by
  unfold weight physicalNonlinearWeight
  exact ((continuous_const.add ((hf.dist hg).div_const w)).pow 16).inv₀ (fun z => by
    have := dist_nonneg (x := f z) (y := g z)
    positivity)

theorem weight_mono (hw : 0 < w) (hs : w ≤ s) (x y : UnitTorus) :
    weight w x y ≤ weight s x y := by
  unfold weight physicalNonlinearWeight
  have ht := hw.trans_le hs
  simp only [← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
      (div_le_div_of_nonneg_left dist_nonneg hw hs)) 16)

theorem weight_compare (hw : 0 < w) (hs : 0 < s) (hu : s ≤ 2*w) (x y : UnitTorus) :
    weight s x y ≤ 2^16*weight w x y := by
  have hh : 1+dist x y/w ≤ 2*(1+dist x y/s) := by
    have hg : dist x y/w ≤ 2*(dist x y/s) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hw hs]
      linarith only [mul_le_mul_of_nonneg_left hu (dist_nonneg (x := x) (y := y))]
    linarith
  have he := pow_le_pow_left₀ (by positivity) hh 16
  rw [mul_pow] at he
  unfold weight physicalNonlinearWeight
  rw [← one_div,← one_div,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact he

theorem heat_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w t : ℝ}, 0 < w → w ≤ 1 → w^2/16 ≤ t → t ≤ w^2/4 →
      ∀ x y : UnitTorus, ‖torusHeatKernel 1 t (x,y)‖ ≤ B*w⁻¹^4*weight w x y := by
  obtain ⟨C,hC,h⟩ := exists_coarsePeriodic_heat_gaussian_bound_on_window
    (by norm_num : (0:ℝ) < 1/16) (by norm_num : (0:ℝ) < 1/4)
  have hl := loss_nonneg 1
  refine ⟨C*Real.exp 1*loss 1,by positivity,?_⟩
  intro w t hw hu h₁ h₂ x y
  letI : Fact (0 < 1/w) := ⟨by positivity⟩
  have hper : 2*Real.sqrt (1/4) ≤ 1/w := by
    refine le_trans ?_ ((one_le_div hw).mpr hu)
    rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have ht : t/w^2 ∈ Icc (1/16:ℝ) (1/4) :=
    ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  let e := torusUVDilation 1 w
  let u := e.symm (x-y)
  have he : e u = x-y := e.apply_symm_apply _
  have hn : dist x y/w = ‖u‖ := by
    rw [dist_eq_norm,← he,norm_torusUVDilation_unit hw,mul_div_cancel_left₀ _ hw.ne']
  have hg := h hper ht u
  have h₀ : Real.exp (-(‖u‖^2/(8*(1/4)))) ≤ Real.exp 1*edge 1 w x y := by
    unfold edge
    rw [← Real.exp_add,hn]
    exact Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg (‖u‖-1)])
  have h₃ := hg.trans (mul_le_mul_of_nonneg_left
    (h₀.trans (mul_le_mul_of_nonneg_left (edge_polynomial zero_lt_one hw x y)
      (Real.exp_nonneg _))) hC)
  change ‖(compactTorusHeat4 1 t (x-y) : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 1 t (x-y) from periodHeat4Real_nonneg _ _ _),
    ← he,show t = w^2*(t/w^2) from (mul_div_cancel₀ _ (by positivity : w^2 ≠ 0)).symm,
    torusUVDilation_heat hw]
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ w⁻¹^4)).trans_eq (by unfold weight; ring)

def Convolution (w C : ℝ) :=
  ∀ x y, (∫ z, weight w x z*weight w z y) ≤ C*w^4*weight w x y

theorem convolution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → Convolution w C := by
  obtain ⟨C,hC,h⟩ := exists_integral_physicalNonlinearWeight_convolution_le
  refine ⟨C,hC,?_⟩
  intro w hw
  letI : Fact (0 < 1/w) := ⟨by positivity⟩
  exact h hw

def lanes (w : ℝ) (x y : UnitTorus) (z : UnitTorus × UnitTorus) :=
  weight w x z.1 * weight w z.1 z.2 * weight w z.2 y

theorem lanes_cont (hw : 0 < w) (x y : UnitTorus) : Continuous (lanes w x y) :=
  by
    have h₁ : Continuous (fun z : UnitTorus × UnitTorus => weight w x z.1) :=
      weight_comp hw (continuous_const (y := x)) continuous_fst
    have h₂ : Continuous (fun z : UnitTorus × UnitTorus => weight w z.2 y) :=
      weight_comp hw continuous_snd (continuous_const (y := y))
    exact (h₁.mul (weight_cont hw)).mul h₂

theorem lanes_pos (hw : 0 < w) (x y : UnitTorus) (z) : 0 < lanes w x y z :=
  mul_pos (mul_pos (weight_pos hw _ _) (weight_pos hw _ _)) (weight_pos hw _ _)

theorem Convolution.twice (h : Convolution w C) (hw : 0 < w) (hc : 0 ≤ C)
    (x y : UnitTorus) :
    (∫ z, lanes w x y z ∂haar) ≤ (C*w^4)^2 * weight w x y := by
  have hi : Integrable (lanes w x y) haar := (lanes_cont hw x y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun z => weight w x z*weight w z y) volume :=
    ((weight_comp hw (continuous_const (y := x)) continuous_id).mul
      (weight_comp hw continuous_id (continuous_const (y := y)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (hj.const_mul (C*w^4)) ?_).trans ?_
  · intro z
    simp only [lanes,mul_assoc,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h z y) (weight_pos hw x z).le).trans_eq ?_
    ring
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h x y) (by positivity : 0 ≤ C*w^4)).trans_eq ?_
  ring


end Critical.Shield.Alarm.OffBall.Source.Arc
