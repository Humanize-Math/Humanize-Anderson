import Critical.ClockTwistCell

/-! Uniform error for the drifted Gaussian trace after completing the square. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}

namespace Twist

def shiftedHeat (G : KineticMatrix) (t v : ℝ) (u : Fin 4 → ℝ) (k : Grid 4) :=
  Real.exp (-(4 * Real.pi^2 * t * v) * matrixForm G (point k+u))

private theorem outer_bounds {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 768*d)
    (hd : 0 < d) (hd' : d ≤ 1/4096) :
    1-2000*d ≤ Real.exp (-z)/(1+d)^2 ∧ Real.exp z/(1-d)^2 ≤ 1+2000*d := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  have h₀ : Real.exp z ≤ 2 := by
    linarith only [he,mul_le_mul_of_nonneg_right (show z ≤ 1/2 by linarith only [hu,hd'])
      (Real.exp_pos z).le]
  have h₁ : Real.exp z ≤ 1+1536*d := by
    linarith only [he,mul_le_mul_of_nonneg_left h₀ hz,hu]
  have hx := mul_le_mul_of_nonneg_right hd' hd.le
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [Real.add_one_le_exp (-z),hu,hd,sq_nonneg d,
      show 0 ≤ d^3 by positivity]
  · have ha : 0 < 1-d := by linarith only [hd']
    rw [div_le_iff₀ (by positivity)]
    linarith only [h₁,hx,hd,show 0 ≤ d^3 by positivity]

theorem calibration (u : Fin 4 → ℝ) (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) (ht : 0 < t) (hv : 0 < v)
    (hd : 0 < d) (hd' : d ≤ 1/4096) (hu : t*v ≤ d^2) :
    |wt G t * (∑' k, shiftedHeat G t v u k) - κ/v^2| ≤ 2000*d*(κ/v^2) := by
  let b := 4 * Real.pi^2 * t * v
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨_,hl,hr⟩ := lattice u hg hG hs hb hd (by linarith only [hd'])
  have hy : 12*b/d ≤ 768*d := by
    rw [div_le_iff₀ hd]
    have hp : Real.pi^2 ≤ 16 := by nlinarith only [Real.pi_le_four,Real.pi_pos]
    unfold b
    linarith only [hu,mul_le_mul_of_nonneg_right hp (show 0 ≤ t*v by positivity)]
  obtain ⟨ha,hc⟩ := outer_bounds (by positivity) hy hd hd'
  have hw : 0 < wt G t := by unfold wt; positivity
  have hm : 0 < κ/v^2 := by have := κ_pos; positivity
  have he (z e : ℝ) (he : 0 < e) :
      wt G t * (Real.exp z * ((Real.pi/(b*e))^2 / Real.sqrt G.det)) =
        Real.exp z/e^2 * (κ/v^2) := by
    unfold wt b κ
    have := Real.pi_pos
    field_simp
    ring
  have h₁ := mul_le_mul_of_nonneg_left hl hw.le
  have h₂ := mul_le_mul_of_nonneg_left hr hw.le
  rw [he _ _ (by positivity)] at h₁
  rw [he _ _ (by linarith only [hd'])] at h₂
  unfold shiftedHeat
  rw [abs_le]
  constructor
  · linarith only [h₁,mul_le_mul_of_nonneg_right ha hm.le]
  · linarith only [h₂,mul_le_mul_of_nonneg_right hc hm.le]

end Twist
end Critical.TwoLoop.Quadrature
