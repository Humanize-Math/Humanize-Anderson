import PaperAlignment.EarlierFocusedCore

/-! The 1/t prefactor of the mask derivative is compensated by the cubic probe amplitude. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
set_option maxHeartbeats 960000

variable {A b L κ γ t T σ E Z W D R δ : ℝ}

def focusUnit (T b A L κ γ σ W D : ℝ) :=
  (pulsePrice T b (L*A^2) A κ * W + pulseLoss T b (L*A^2) A γ * D / σ)/T

theorem focusUnit_nn (hT : 0 < T) (hb : 0 < b) (hσ : 0 < σ)
    (hW : 0 ≤ W) (hD : 0 ≤ D) : 0 ≤ focusUnit T b A L κ γ σ W D := by
  unfold focusUnit pulsePrice pulseLoss
  positivity

theorem focusUnit_le (ht : 0 < t) (hT : t ≤ T) (hb : 0 < b) (hσ : 0 < σ)
    (hW : 0 ≤ W) (hD : 0 ≤ D) (hw : R ≤ W*E) (hd : δ ≤ D*E)
    (hE : 0 ≤ E) (hZ : focusUnit T b A L κ γ σ W D ≤ Z) :
    σ*(pulsePrice t b (L*A^2) A κ * R) + pulseLoss t b (L*A^2) A γ * δ ≤
      σ*(t*(Z*E)) := by
  have hT' := ht.trans_le hT
  let c := σ*((1/b^5)*(Real.exp κ*(L*A^2*A))^2*W) +
    (1/b^3)*(3*(L*A^2*A)^2)*Real.exp (-(γ*A^2))*D
  have hc : 0 ≤ c := by unfold c;positivity
  have hp : 0 ≤ pulsePrice t b (L*A^2) A κ := by unfold pulsePrice;positivity
  have hq : 0 ≤ pulseLoss t b (L*A^2) A γ := by unfold pulseLoss;positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hp) hσ.le)
    (mul_le_mul_of_nonneg_left hd hq)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hZ hE) ht.le) hσ.le)
  calc
    _ = t^2*(t*(c*E)) := by unfold pulsePrice pulseLoss c;ring
    _ ≤ T^2*(t*(c*E)) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hT 2) (by positivity)
    _ = _ := by unfold focusUnit pulsePrice pulseLoss c;field_simp;ring

theorem focusUnit_bound (ht : 0 < t) (hT : t ≤ T) (hb : 0 < b) (hσ : 0 < σ)
    (hW : 0 ≤ W) (hD : 0 ≤ D) (hw : R ≤ W) (hd : δ ≤ D)
    (hZ : focusUnit T b A L κ γ σ W D ≤ Z) :
    σ*(pulsePrice t b (L*A^2) A κ * R) + pulseLoss t b (L*A^2) A γ * δ ≤
      σ*(t*Z) := by
  simpa only [mul_one] using focusUnit_le ht hT hb hσ hW hD
    (hw.trans_eq (mul_one W).symm) (hd.trans_eq (mul_one D).symm) zero_le_one hZ

theorem focusUnit_pair (ht : 0 < t) (hT : t ≤ T) (hb : 0 < b) (hσ : 0 < σ)
    (hW : 0 ≤ W) (hD : 0 ≤ D)
    {R' δ' : ℝ} (hw : R ≤ W*E) (hd : δ ≤ D*E) (hw' : R' ≤ W*E) (hd' : δ' ≤ D*E)
    (hE : 0 ≤ E) (hZ : 3*focusUnit T b A L κ γ σ W D ≤ Z) :
    2*(σ*(pulsePrice t b (L*A^2) A κ * R) + pulseLoss t b (L*A^2) A γ * δ) +
      (σ*(pulsePrice t b (L*A^2) A κ * R') + pulseLoss t b (L*A^2) A γ * δ') ≤
      σ*(t*(Z*E)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hZ hE) ht.le) hσ.le)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (focusUnit_le (L:=L) (A:=A) (κ:=κ) (γ:=γ) ht hT hb hσ hW hD hw hd hE le_rfl) (by norm_num))
    (focusUnit_le (L:=L) (A:=A) (κ:=κ) (γ:=γ) ht hT hb hσ hW hD hw' hd' hE le_rfl)).trans_eq ?_
  ring

end Critical.Shield.Method.Vary.Gauge.Board