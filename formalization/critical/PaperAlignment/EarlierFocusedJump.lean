import PaperAlignment.EarlierPulsePair
import PaperAlignment.EarlierFocusedAnnulus

/-! Two-column evaluation using a wide bound for both samples and a sharper bound on a smaller ball. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance earlierFocusedJumpUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem earlier_jump_one (hr : 0 < r) (hS : 0 ≤ S)
    (hy : dist x p.2 ≤ S/240) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hu : EarlierOn x S T L)
    (hf : ∀ u, CompactInput (a.G z (normalPulse a u)) u r (C/a.S) δ)
    (ht : ‖T‖*Real.exp (-(δ/2*(S/r/10))) ≤ L) :
    ‖Reading.jump a z T p‖ ≤ 3*C^2*(a.S*L) := by
  have ha := a.positive
  have hc := (norm_nonneg _).trans (hf p.1).1
  have hh := hu.compact hr hS hy hδ hL (hf p.2)
  have he : ‖T‖*Real.exp (-(δ*(S/r/10))) ≤ L := le_trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (half_le_self hδ) (by positivity))))
        (norm_nonneg _)) ht
  rw [earlier_jump_normal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul (hf _).1 (hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add he le_rfl) hc)) (norm_nonneg _) hc)) (by positivity : 0 ≤ a.S^3)).trans_eq ?_
  field_simp
  ring

def focusJumpChange (C D K : ℝ) :=
  3*(2*C+D)*C + 3*C*(2*C+D) + C^2*(6+2*K)

theorem earlier_jump_twin (hr : 0 < r) (hR : 0 ≤ R) (hS : R ≤ S)
    (hy : dist x p.2 ≤ R/240) (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (he : E ≤ 1) (hγ : Real.exp (-(γ/2*M)) ≤ E)
    (hδ' : Real.exp (-(δ*(R/r/10))) ≤ E)
    (hu : EarlierOn x S T L) (hv : EarlierOn x S U L)
    (hd : EarlierOn x R (U-T) (K*(L*E)))
    (hf : ∀ u, CompactInput (a.G z (normalPulse a u)) u r (C/a.S) δ)
    (hg : ∀ u, CompactInput (a.G z' (normalPulse a u)) u r (C/a.S) δ)
    (hc : ∀ u ∈ ({p.1,p.2}:Set UnitTorus),
      ‖a.G z' (normalPulse a u)-a.G z (normalPulse a u)‖ ≤ D/a.S * Real.exp (-(γ*M)))
    (ht : ‖T‖*Real.exp (-(δ/2*(S/r/10))) ≤ L*E)
    (ht' : ‖U‖*Real.exp (-(δ/2*(S/r/10))) ≤ L*E) :
    ‖Reading.jump a z' U p - Reading.jump a z T p‖ ≤
      focusJumpChange C D K * (a.S*L) * E := by
  let f (u) := a.G z (normalPulse a u)
  let g (u) := a.G z' (normalPulse a u)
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
  rw [earlier_jump_normal,earlier_jump_normal,← mul_sub,h₄,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₆ h₇)) h₈)) (by positivity : 0 ≤ a.S^3)).trans_eq ?_
  unfold focusJumpChange
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Board