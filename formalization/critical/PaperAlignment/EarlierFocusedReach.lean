import PaperAlignment.EarlierFocusedJump
import Critical.TransitHeatInsert

/-! The radius of propagation of an insertion sum is the largest of the radii of the summands. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance earlierFocusedReachUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3100000
set_option Elab.async false

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body
variable {Ω : Type} [MeasurableSpace Ω] {β C δ S R r L D K : ℝ} {a : Contact (ℕ → Ω) β}
  {z z' : ℕ → Ω} {u x : UnitTorus} {p : PT}


variable {T U : Op} {E γ M : ℝ}


open Shot.Backheat

def ShortJump (r : ℝ) (T : Op) :=
  ∀ {x : UnitTorus} {R : ℝ} {f : UV}, Confined x R f → Confined x (R+r/5) (T f)

theorem ShortJump.smul (h : ShortJump r T) (c : ℝ) : ShortJump r (c • T) := by
  intro x R f hf
  rw [ContinuousLinearMap.smul_apply,←Complex.coe_smul]
  exact (h hf).scale _

theorem earlier_jump_separation (hr : 0 < r) (hR : r ≤ R) (hS : R ≤ S)
    (hy : dist x p.2 ≤ S/240) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hE : 0 ≤ E) (he : E ≤ 1) (hδ' : Real.exp (-(δ*(R/r/10))) ≤ E)
    (hu : EarlierOn x S T L)
    (hf : ∀ u, CompactInput (a.G z (normalPulse a u)) u r (C/a.S) δ)
    (ht : ‖T‖*Real.exp (-(δ/2*(S/r/10))) ≤ L*E)
    (hd : R ≤ dist p.1 p.2) (hs : ShortJump r T) :
    ‖Reading.jump a z T p‖ ≤ 9*C^2*(a.S*L)*E := by
  let f (u) := a.G z (normalPulse a u)
  have ha := a.positive
  have hp := (norm_nonneg _).trans (hf p.1).1
  have hR₀ := hr.le.trans hR
  have hS₀ := hR₀.trans hS
  have hm := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hS hr.le) (by norm_num : (0:ℝ) ≤ 10)) hδ))
  have hd' := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (half_le_self hδ) (show 0 ≤ S/r/10 by positivity)))
  have ht₀ := (mul_le_mul_of_nonneg_left hd' (norm_nonneg T)).trans ht
  have ht₁ := (hu.compact hr hS₀ hy hδ hL (hf p.2)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (ht₀.trans (mul_le_of_le_one_right hL he)) le_rfl) hp)
  obtain ⟨u,hu₁,hu₂⟩ := (hf p.1).2 (R/r/10) (by positivity)
  obtain ⟨v,hv₁,hv₂⟩ := (hf p.2).2 (R/r/10) (by positivity)
  obtain ⟨w,hw₁,hw₂⟩ := (hf p.2).2 (S/r/10) (by positivity)
  have hv : Confined p.2 (R/r/10*r) (v:UV) := hv₁.mono fun _ hy hd => hy (not_le_of_gt hd)
  have h₀ : ⟪(u:UV), T (v:UV)⟫_ℂ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hu₁,hs hv] with y hu' hv'
    rw [Pi.zero_apply]
    by_cases h : dist y p.1 ≤ R/r/10*r
    · have hq : R/r/10*r = R/10 := by field_simp <;> ring
      rw [hv' (by linarith only [h,hR,hr,hd,hq,dist_triangle p.1 y p.2,dist_comm y p.1]),inner_zero_right]
    rw [hu' h,inner_zero_left]
  have hu₃ := hu₂.trans (mul_le_mul_of_nonneg_left hδ' hp)
  have hu₄ : ‖(u:UV)‖ ≤ 2*(C/a.S) := by
    have hh := norm_sub_norm_le (u:UV) (f p.1)
    rw [norm_sub_rev] at hh
    change ‖(u:UV)‖- ‖a.G z (normalPulse a p.1)‖ ≤ _ at hh
    unfold f at hh
    linarith only [hh,hu₃.trans (mul_le_of_le_one_right hp he),(hf p.1).1]
  have h₁ : Screen.Supported (w-v) (testing (S/5) x) := by
    have hv' : Screen.Supported v (testing (S/r/10*r) p.2) := by
      exact hv₁.mono fun _ hy hn => hy fun h => hn
        (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right hS hr.le) (by norm_num : (0:ℝ) ≤ 10)) hr.le) h)
    unfold Screen.Supported
    rw [Submodule.coe_sub]
    filter_upwards [Room.testing_shift hr hS₀ hy hw₁,Room.testing_shift hr hS₀ hy hv',
      Lp.coeFn_sub (w:UV) (v:UV)] with y h₁ h₂ h₃
    intro hn
    rw [h₃,Pi.sub_apply,h₁ hn,h₂ hn,sub_zero]
  have h₂ : ‖((w-v:UnitTorusDomain):UV)‖ ≤ 2*(C/a.S)*E := by
    rw [Submodule.coe_sub,show (w:UV)-(v:UV) = (f p.2-(v:UV))-(f p.2-(w:UV)) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add
      (hv₂.trans (mul_le_mul_of_nonneg_left hδ' hp))
      (hw₂.trans (mul_le_mul_of_nonneg_left (hm.trans hδ') hp))).trans_eq (by ring))
  have h₃ : ‖T (f p.2 - (v:UV))‖ ≤ 3*(C/a.S)*L*E := by
    rw [show f p.2 - (v:UV) = (f p.2 - (w:UV)) + ((w-v:UnitTorusDomain):UV) by
      rw [Submodule.coe_sub];abel,map_add]
    have h₃' := ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw₂ (norm_nonneg T))).trans
      ((le_of_eq (mul_left_comm _ _ _)).trans (mul_le_mul_of_nonneg_left ht₀ hp))
    exact (norm_add_le _ _).trans ((add_le_add h₃' ((hu _ h₁).trans
      (mul_le_mul_of_nonneg_left h₂ hL))).trans_eq (by ring))
  rw [earlier_jump_normal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    show ⟪f p.1,T (f p.2)⟫_ℂ =
      ⟪f p.1-(u:UV),T (f p.2)⟫_ℂ + ⟪(u:UV),T (f p.2-(v:UV))⟫_ℂ by
        rw [inner_sub_left,map_sub,inner_sub_right,h₀];abel]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul hu₃ ht₁ (norm_nonneg _) (by positivity)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul hu₄ h₃ (norm_nonneg _) (by positivity)))))
      (by positivity : 0 ≤ a.S^3)).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Board