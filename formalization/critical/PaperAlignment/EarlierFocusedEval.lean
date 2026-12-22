import PaperAlignment.EarlierOn

/-! Local estimates for a quadratic insertion in a full frozen probe.
Large global norms are paid only in the far tail. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance earlierFocusedEvalUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator

variable {t r γ δ R C D E L K : ℝ} {a x : UnitTorus} {g g' : UV} {T T' : Op}

def focusTest (t : ℝ) (g : UV) (T : Op) := (⟪g,T g⟫_ℂ).re/t

theorem focusTest_single (ht : 0 < t) (hr : 0 < r) (hR : 0 ≤ R)
    (hx : dist x a ≤ R/240) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hf : CompactInput g a r (t*C) δ) (h : EarlierOn x R T D)
    (he : ‖T‖*Real.exp (-(δ*(R/r/10))) ≤ L) :
    |focusTest t g T| ≤ t*C^2*(L+2*D) := by
  have hp := h.compact hr hR hx hδ hD hf
  have hc := (norm_nonneg _).trans hf.1
  unfold focusTest
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine (mul_le_mul hf.1 hp (norm_nonneg _) hc).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add he le_rfl) hc) hc).trans_eq (by ring)

theorem focusTest_sub (t : ℝ) (g : UV) (T T' : Op) :
    focusTest t g T - focusTest t g T' = focusTest t g (T-T') := by
  rw [focusTest,focusTest,focusTest,ContinuousLinearMap.sub_apply,inner_sub_right,
    Complex.sub_re,sub_div]

theorem focusTest_column {V : ℝ} (ht : 0 < t) (hr : 0 < r) (hR : 0 ≤ R)
    (hx : dist x a ≤ R/240) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hf : CompactInput g a r (t*C) δ) (hf' : CompactInput g' a r (t*C) δ)
    (hd : ‖g-g'‖ ≤ t*C*Real.exp (-(γ*V))) (h : EarlierOn x R T D)
    (he : ‖T‖*Real.exp (-(δ/2*(R/r/10))) ≤ L) :
    |focusTest t g T-focusTest t g' T| ≤
      t*C^2*(6*Real.exp (-(γ/2*V)))*(L+2*D) := by
  have hc := (norm_nonneg _).trans hf.1
  have h₀ : ‖T‖*Real.exp (-(δ*(R/r/10))) ≤ L :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (half_le_self hδ) (by positivity))))
        (norm_nonneg _)) he
  have hp := (h.compact hr hR hx hδ hD hf).trans
    (mul_le_mul_of_nonneg_left (add_le_add h₀ le_rfl) hc)
  have hg := hf.twin hf' hc hd
  have hc' := (norm_nonneg _).trans hg.1
  have hp' := (h.compact hr hR hx (by positivity : 0 ≤ δ/2) hD hg).trans
    (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) hc')
  unfold focusTest
  rw [←sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht,←Complex.sub_re,
    show ⟪g,T g⟫_ℂ-⟪g',T g'⟫_ℂ = ⟪g-g',T g⟫_ℂ + ⟪g',T (g-g')⟫_ℂ by
      rw [inner_sub_left,map_sub,inner_sub_right];abel]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  exact (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul hg.1 hp (norm_nonneg _) hc'))
    ((norm_inner_le_norm _ _).trans (mul_le_mul hf'.1 hp' (norm_nonneg _) hc))).trans_eq (by ring)

end Critical.Shield.Method.Vary.Gauge.Board