import PaperAlignment.PowerLensContactPrice

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 1500000


def immediate_order (a v : ℕ) : ℝ := 128*((a:ℝ)+(↑(v+9):ℝ)+3)

def ImmediateRate (A c : ℝ) (a v : ℕ) :=
  ∀ {H : ℝ}, 0 ≤ H →
      A^(-immediate_order a v/128)*(A^a*(A^6*H)) +
        Real.exp (-(256*(c+4))*A/256)*(Real.exp (c*A)*(A^6*H)) +
        (A^(36+v))⁻¹*(A^6*H) ≤ (A^(v+2))⁻¹*H

theorem immediate_rate (a v : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ A : ℝ in atTop, ImmediateRate A c a v := by
  filter_upwards [eventually_ge_atTop (2:ℝ),contact_price a (v+9) hc] with A hA he
  intro H hh
  have ha : 1 ≤ A := by linarith
  have hp : 0 < A := by linarith
  have hy : 0 ≤ A^6*H := by positivity
  have hx := he hy hy (le_mul_of_one_le_left hy (Real.one_le_exp_iff.mpr hp.le))
  have hz : 0 ≤ Real.exp (-3*A)*(A^6*H) := by positivity
  have h₁ : A^(-immediate_order a v/128)*(A^a*(A^6*H)) +
      Real.exp (-(256*(c+4))*A/256)*(Real.exp (c*A)*(A^6*H)) ≤ (A^(v+9))⁻¹*(A^6*H) :=
    (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hz) (by unfold immediate_order;positivity))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hz) (by positivity))).trans
        ((le_add_of_nonneg_right hz).trans hx)
  have h₂ : (A^(36+v))⁻¹*(A^6*H) ≤ (A^(v+9))⁻¹*(A^6*H) :=
    mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ ha (by omega))) hy
  refine (add_le_add h₁ h₂).trans ?_
  rw [←two_mul,show v+9 = (v+2)+7 by omega,pow_add,mul_inv]
  calc
    _ ≤ A*((A^(v+2))⁻¹*(A^7)⁻¹*(A^6*H)) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by field_simp; ring
end Critical.Shield.Method.Vary.Gauge.Board
end
