import PaperAlignment.GapExponential
import FixedMass.PhysicalHeatCumulantSymmetry

/-! A mixed difference is itself a smoothed operator. Halving the
smoothing time controls one further difference, with constants
independent of the operator and of the width. -/
noncomputable section
namespace Critical.Shield.Endpoint
open MeasureTheory Filter Set FixedMass PAM4D
open scoped NNReal Topology FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

variable {w σ t M : ℝ} 

def move (a : UnitTorus) : UnitTorusOperator :=
  (torusTranslationIsometry a).toContinuousLinearEquiv.toContinuousLinearMap

def shifted (V : UnitTorusOperator) (p : Pair) : UnitTorusOperator :=
  (move p.1).adjoint ∘L V ∘L move p.2

def step (u : Axis w) (h : ℝ) (V : UnitTorusOperator) :=
  ((h⁻¹:ℝ):ℂ) • (shifted V (u.shift h) - V)

theorem step_kernel (ht : 0 < t) (u : Axis w) (h : ℝ) (V : UnitTorusOperator) :
    physicalHeatSmoothedKernel ht (step u h V) = diff u h (physicalHeatSmoothedKernel ht V) := by
  funext p
  simp only [physicalHeatSmoothedKernel,step,shifted,diff,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,inner_smul_right,
    inner_sub_right,ContinuousLinearMap.adjoint_inner_right]
  have hm (a x : UnitTorus) : move a (physicalHeatVector ht x) =
      physicalHeatVector ht (a+x) := physicalHeatVector_translate ht a x
  rw [hm,hm,Complex.real_smul]
  rfl

theorem gain_one (hσ : 0 < σ) (hσ' : σ ≤ 1/16) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 →
      let hs := mul_pos hσ (sq_pos_of_pos hw)
      ∀ {M : ℝ}, 0 ≤ M → ∀ V : UnitTorusOperator, Bounds w 0 (physicalHeatSmoothedKernel hs V) M →
      Bounds w 1 (physicalHeatSmoothedKernel (add_pos hs hs) V) (M*D) := by
  obtain ⟨C,hC,hHeat⟩ := exists_integral_abs_unitTorusHeat_firstDifference_le hσ
  refine ⟨2*C,by positivity,?_⟩
  intro w hw hu hs M hM V hK u t htt p
  by_cases ht : t = 0
  · simp only [diff,ht,inv_zero,zero_smul,norm_zero]
    positivity
  letI : Fact (0 < (1:ℝ)/w) := ⟨by positivity⟩
  have hL : 2*Real.sqrt (4*σ) ≤ 1/w := by
    refine le_trans ?_ ((le_div_iff₀ hw).mpr (by rw [one_mul]; exact hu) : (1:ℝ) ≤ 1/w)
    have h := Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ)/2 ∧ 4*σ ≤ (1/2:ℝ)^2 by constructor <;> linarith)
    linarith only [h]
  let q := u.shift t+p
  have h₁ : dist p.1 q.1 ≤ w*|t| := by
    change dist p.1 ((u.shift t).1+p.1) ≤ _
    rw [dist_comm,dist_add_self_left,←dist_zero_right]
    exact u.fst t
  have h₂ : dist p.2 q.2 ≤ w*|t| := by
    change dist p.2 ((u.shift t).2+p.2) ≤ _
    rw [dist_comm,dist_add_self_left,←dist_zero_right]
    exact u.snd t
  have hm := mul_le_of_le_one_right hw.le htt
  have hl := norm_physicalHeatSmoothedKernel_sub_le_L1_probes hs hs V p.1 p.2 q.1 q.2
    hM (fun x y => hK (x,y))
  have hUL := add_le_add (hHeat hw hL _ _ (h₁.trans hm)) (hHeat hw hL _ _ (h₂.trans hm))
  have hb {r : ℝ} (hr : r ≤ w*|t|) : C*(r/w) ≤ C*|t| := by
    rw [mul_comm w] at hr
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hw).mpr hr) hC
  rw [diff,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr ht)]
  exact (hl.trans (mul_le_mul_of_nonneg_left (hUL.trans (add_le_add (hb h₁) (hb h₂))) hM)).trans_eq
    (by ring)

theorem gain (hσ : 0 < σ) (hσ' : σ ≤ 1/16) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 →
      let hs := mul_pos hσ (sq_pos_of_pos hw)
      ∀ {M : ℝ}, 0 ≤ M → ∀ (n : ℕ) (V : UnitTorusOperator),
      Bounds w n (physicalHeatSmoothedKernel hs V) M →
      Bounds w (n+1) (physicalHeatSmoothedKernel (add_pos hs hs) V) (M*D) := by
  obtain ⟨D,hD,h⟩ := gain_one hσ hσ'
  refine ⟨D,hD,?_⟩
  intro w hw hu hs M hM n
  induction n with
  | zero => exact h hw hu hM
  | succ n ih =>
    intro V hV u t ht
    rw [←step_kernel]
    apply ih
    rw [step_kernel]
    exact hV u t ht

end Critical.Shield.Endpoint