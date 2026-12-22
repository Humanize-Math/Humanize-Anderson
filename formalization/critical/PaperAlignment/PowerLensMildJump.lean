import PaperAlignment.PowerLensMildMotion
import PaperAlignment.PowerLensOuter
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance lensMildJumpUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {τ : ℝ} (hτ : 0 < τ)
theorem mild_jump_normal (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :
    Reading.shortJump a hτ z T p = ((a.S^3:ℝ):ℂ) *
      ⟪a.G z (shortNormal a hτ p.1),T (a.G z (shortNormal a hτ p.2))⟫_ℂ := by
  rw [Reading.shortJump,shortNormal,shortNormal,map_smul,map_smul,map_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.ofReal_inv,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_pow]
  unfold Reading.shortPulse
  ring

theorem mild_jump_one (hr : 0 < r) (hS : 0 ≤ S)
    (hy : dist x p.2 ≤ S/240) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hu : EarlierOn x S T L)
    (hf : ∀ u, CompactInput (a.G z (shortNormal a hτ u)) u r (C/a.S) δ)
    (ht : ‖T‖*Real.exp (-(δ/2*(S/r/10))) ≤ L) :
    ‖Reading.shortJump a hτ z T p‖ ≤ 3*C^2*(a.S*L) := by
  have ha := a.positive
  have hc := (norm_nonneg _).trans (hf p.1).1
  have hh := hu.compact hr hS hy hδ hL (hf p.2)
  have he : ‖T‖*Real.exp (-(δ*(S/r/10))) ≤ L := le_trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (half_le_self hδ) (by positivity))))
        (norm_nonneg _)) ht
  rw [mild_jump_normal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul (hf _).1 (hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add he le_rfl) hc)) (norm_nonneg _) hc)) (by positivity : 0 ≤ a.S^3)).trans_eq ?_
  field_simp
  ring


theorem mild_jump_twin (hr : 0 < r) (hR : 0 ≤ R) (hS : R ≤ S)
    (hy : dist x p.2 ≤ R/240) (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (he : E ≤ 1) (hγ : Real.exp (-(γ/2*M)) ≤ E)
    (hδ' : Real.exp (-(δ*(R/r/10))) ≤ E)
    (hu : EarlierOn x S T L) (hv : EarlierOn x S U L)
    (hd : EarlierOn x R (U-T) (K*(L*E)))
    (hf : ∀ u, CompactInput (a.G z (shortNormal a hτ u)) u r (C/a.S) δ)
    (hg : ∀ u, CompactInput (a.G z' (shortNormal a hτ u)) u r (C/a.S) δ)
    (hc : ∀ u ∈ ({p.1,p.2}:Set UnitTorus),
      ‖a.G z' (shortNormal a hτ u)-a.G z (shortNormal a hτ u)‖ ≤ D/a.S * Real.exp (-(γ*M)))
    (ht : ‖T‖*Real.exp (-(δ/2*(S/r/10))) ≤ L*E)
    (ht' : ‖U‖*Real.exp (-(δ/2*(S/r/10))) ≤ L*E) :
    ‖Reading.shortJump a hτ z' U p - Reading.shortJump a hτ z T p‖ ≤
      focusJumpChange C D K * (a.S*L) * E := by
  let f (u) := a.G z (shortNormal a hτ u)
  let g (u) := a.G z' (shortNormal a hτ u)
  have ha := a.positive
  have hp := (norm_nonneg _).trans (hf p.1).1
  have hs := hR.trans hS
  have hy' : dist x p.2 ≤ S/240 := by linarith only [hy,hS]
  have hv₀ := hv.compact hr hs hy' hδ hL (hg p.2)
  have ht₀ := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (half_le_self hδ) (show 0 ≤ S/r/10 by positivity)))
  have ht₁ := (mul_le_mul_of_nonneg_left ht₀ (norm_nonneg U)).trans
    (ht'.trans (mul_le_of_le_one_right hL he))
  have hv₁ := hv₀.trans (mul_le_mul_of_nonneg_left (add_le_add ht₁ le_rfl) hp)
  have ht₂ : ‖U-T‖*Real.exp (-(δ*(S/r/10))) ≤ L*E+L*E := by
    refine (mul_le_mul (norm_sub_le _ _) ht₀ (Real.exp_pos _).le (by positivity)).trans ?_
    rw [add_mul]
    exact add_le_add ht' ht
  have h₀ (u) (h : u ∈ ({p.1,p.2}:Set UnitTorus)) := (hg u).twin (hf u)
    (show 0 ≤ D/a.S by positivity) (hc u h)
  have h₁ (u) (h : u ∈ ({p.1,p.2}:Set UnitTorus)) := (h₀ u h).1.trans
    (mul_le_mul_of_nonneg_left hγ (by positivity))
  have h₂ := hu.compact hr hs hy' (by positivity : 0 ≤ δ/2) hL (h₀ p.2 (by simp))
  have h₂' := h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left hγ (by positivity))
    (add_le_add (ht.trans (mul_le_of_le_one_right hL he)) le_rfl) (by positivity) (by positivity))
  have h₄ : ⟪g p.1,U (g p.2)⟫_ℂ - ⟪f p.1,T (f p.2)⟫_ℂ =
      ⟪g p.1-f p.1,U (g p.2)⟫_ℂ + ⟪f p.1,T (g p.2-f p.2)⟫_ℂ +
        ⟪f p.1,(U-T) (g p.2)⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right,ContinuousLinearMap.sub_apply,
      inner_sub_right]
    abel
  have h₅ := hd.focus_twin hu hv hr hR hS hy hδ hL hL (by positivity) (hg p.2)
  have h₅' := h₅.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht₂
    (mul_le_mul_of_nonneg_left hδ' (by positivity))) le_rfl) hp)
  have h₆ := (norm_inner_le_norm (𝕜 := ℂ) (g p.1-f p.1) (U (g p.2))).trans
    (mul_le_mul (h₁ p.1 (by simp)) hv₁ (norm_nonneg _) (by positivity))
  have h₇ := (norm_inner_le_norm (𝕜 := ℂ) (f p.1) (T (g p.2-f p.2))).trans
    (mul_le_mul (hf p.1).1 h₂' (norm_nonneg _) hp)
  have h₈ := (norm_inner_le_norm (𝕜 := ℂ) (f p.1) ((U-T) (g p.2))).trans
    (mul_le_mul (hf p.1).1 h₅' (norm_nonneg _) hp)
  rw [mild_jump_normal,mild_jump_normal,← mul_sub,h₄,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₆ h₇)) h₈)) (by positivity : 0 ≤ a.S^3)).trans_eq ?_
  unfold focusJumpChange
  field_simp
  ring



theorem mild_jump_separation (hr : 0 < r) (hR : r ≤ R) (hS : R ≤ S)
    (hy : dist x p.2 ≤ S/240) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hE : 0 ≤ E) (he : E ≤ 1) (hδ' : Real.exp (-(δ*(R/r/10))) ≤ E)
    (hu : EarlierOn x S T L)
    (hf : ∀ u, CompactInput (a.G z (shortNormal a hτ u)) u r (C/a.S) δ)
    (ht : ‖T‖*Real.exp (-(δ/2*(S/r/10))) ≤ L*E)
    (hd : R ≤ dist p.1 p.2) (hs : ShortJump r T) :
    ‖Reading.shortJump a hτ z T p‖ ≤ 9*C^2*(a.S*L)*E := by
  let f (u) := a.G z (shortNormal a hτ u)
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
    change ‖(u:UV)‖- ‖a.G z (shortNormal a hτ p.1)‖ ≤ _ at hh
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
  rw [mild_jump_normal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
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

end

