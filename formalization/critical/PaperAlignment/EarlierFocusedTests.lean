import PaperAlignment.EarlierFocusedAnnulus

/-! Probe row bounds after subtracting the old-boundary contribution. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance earlierFocusedTestsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator

variable {t r γ δ R C D E L K : ℝ} {a x : UnitTorus} {g g' : UV} {T T' : Op}



variable {S : ℝ}


variable {σ Z V : ℝ} {a₀ a₁ : ℂ}

def focusFactor (C : ℝ) := 32*(1+C^2)

theorem focus_old_abs {Z : ℝ} (hσ : 0 < σ) (h : ‖a₀‖ ≤ σ*Z) :
    |-a₀.re/σ| ≤ Z := by
  rw [abs_div,abs_neg,abs_of_pos hσ,div_le_iff₀ hσ,mul_comm]
  exact (Complex.abs_re_le_norm _).trans h

theorem focus_bound_single (ht : 0 < t) (hσ : 0 < σ) (hr : 0 < r) (hR : 0 ≤ R)
    (hx : dist x a ≤ R/240) (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (hf : CompactInput g a r (t*C) δ) (h : EarlierOn x R T D)
    (he : ‖T‖*Real.exp (-(δ*(R/r/10))) ≤ Z) (ho : ‖a₀‖ ≤ σ*(t*Z)) :
    |-a₀.re/σ - focusTest t g T| ≤ t*(focusFactor C*(Z+D)) := by
  refine (abs_sub _ _).trans ((add_le_add (focus_old_abs hσ ho)
    (focusTest_single ht hr hR hx hδ hD hf h he)).trans ?_)
  unfold focusFactor
  have hh : 0 ≤ t*C^2*D := by positivity
  have hh' : 0 ≤ t*C^2*Z := by positivity
  linarith only [hh,hh',mul_nonneg ht.le hZ,mul_nonneg ht.le hD]

theorem focus_bound_twin (ht : 0 < t) (hσ : 0 < σ) (hr : 0 < r) (hR : 0 ≤ R) (hS : R ≤ S)
    (hx : dist x a ≤ R/240) (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hZ : 0 ≤ Z) (hE : E ≤ 1)
    (hf : CompactInput g a r (t*C) δ) (hf' : CompactInput g' a r (t*C) δ)
    (hd : ‖g-g'‖ ≤ t*C*Real.exp (-(γ*V)))
    (h : EarlierOn x R (T'-T) D) (h₁ : EarlierOn x S T Z) (h₂ : EarlierOn x S T' Z)
    (he : ‖T‖*Real.exp (-(δ/2*(S/r/10))) ≤ Z*E)
    (he' : ‖T'‖*Real.exp (-(δ/2*(S/r/10))) ≤ Z*E)
    (hw : Real.exp (-(γ/2*V)) ≤ E) (hw' : Real.exp (-(δ*(R/r/10))) ≤ E)
    (ho : ‖a₀-a₁‖ ≤ σ*(t*(Z*E))) (ho' : ‖a₁‖ ≤ σ*(t*Z)) :
    |(-a₀.re/σ-focusTest t g T) - (-a₁.re/σ-focusTest t g' T')| ≤
      t*(focusFactor C*(Z*E+D)) ∧
    |-a₁.re/σ-focusTest t g' T'| ≤ t*(focusFactor C*Z) := by
  have hc := (norm_nonneg _).trans hf.1
  have hx' : dist x a ≤ S/240 := by linarith only [hx,hS]
  have hS' := hR.trans hS
  have hE' := (Real.exp_pos _).le.trans hw
  have he₀ := mul_le_of_le_one_right hZ hE
  have hs := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (half_le_self hδ) (show 0 ≤ S/r/10 by positivity)))
  have hb := focusTest_column ht hr hS' hx' hδ hZ hf hf' hd h₁ (he.trans he₀)
  have hc₀ : ‖T'-T‖*Real.exp (-(δ*(S/r/10))) ≤ Z*E+Z*E := by
    refine (mul_le_mul (norm_sub_le _ _) hs (Real.exp_pos _).le (by positivity)).trans ?_
    rw [add_mul]
    exact add_le_add he' he
  have hc₁ := h.focus_twin h₁ h₂ hr hR hS hx hδ hZ hZ hD hf'
  have hc₂ : |focusTest t g' T'-focusTest t g' T| ≤
      t*C^2*(Z*E+Z*E+2*(Z+Z)*E+2*D) := by
    rw [focusTest_sub,focusTest,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul hf'.1 (hc₁.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hc₀
      (mul_le_mul_of_nonneg_left hw' (by positivity))) le_rfl) hc)) (norm_nonneg _) hc).trans_eq (by ring)
  have hh : |focusTest t g T - focusTest t g' T'| ≤
      t*C^2*(6*E)*(Z+2*Z) + t*C^2*(Z*E+Z*E+2*(Z+Z)*E+2*D) := by
    rw [abs_sub_comm (focusTest t g' T')] at hc₂
    exact (abs_sub_le _ _ _).trans (add_le_add (hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) (by positivity))
      (by positivity))) hc₂)
  constructor
  · rw [sub_sub_sub_comm,← sub_div,show -a₀.re - -a₁.re = -(a₀-a₁).re by rw [Complex.sub_re];ring]
    refine (abs_sub _ _).trans ((add_le_add (focus_old_abs hσ ho) hh).trans ?_)
    unfold focusFactor
    linarith only [show 0 ≤ t*C^2*D by positivity,show 0 ≤ t*C^2*Z*E by positivity,
      show 0 ≤ t*Z*E by positivity,mul_nonneg ht.le hD]
  refine (abs_sub _ _).trans ((add_le_add (focus_old_abs hσ ho')
    (focusTest_single ht hr hS' hx' hδ hZ hf' h₂
      ((mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans (he'.trans he₀)))).trans ?_)
  unfold focusFactor
  linarith only [show 0 ≤ t*C^2*Z by positivity,mul_nonneg ht.le hZ]

end Critical.Shield.Method.Vary.Gauge.Board