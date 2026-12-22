import Critical.ClockQuadratureZero
import Critical.ClockProfileDet

/-! A determinant expansion for two-sided perturbations of the lattice heat trace. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes
set_option maxHeartbeats 550000

variable {G D : KineticMatrix} {t v d h : ℝ}

theorem displaced (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/32))
    (hs : ∀ i j, G i j = G j i) (hD : ∀ i j, |D i j| ≤ 2)
    (hr : ∀ i j, D i j = D j i) (hd' : d ≤ 1/128) (hh : |h| ≤ d) :
    let H := G+h • D
    let u := Real.sqrt H.det/Real.sqrt G.det
    matrixCube H (1/8) ∧ (∀ i j, H i j = H j i) ∧ 0 < Real.sqrt H.det ∧
    1/2 ≤ u ∧ |1/u - (1-h*(G⁻¹*D).trace/2)| ≤ 6100*d^2 := by
  let H := G+h • D
  let u := Real.sqrt H.det/Real.sqrt G.det
  have hw (i j) : |(h • D) i j| ≤ 2*d := by
    rw [Matrix.smul_apply,smul_eq_mul,abs_mul,mul_comm]
    exact mul_le_mul (hD i j) hh (abs_nonneg _) (by norm_num)
  obtain ⟨hl,hu⟩ := Physical.determinant_bound hg
    (fun i j => (hG i j).trans (by norm_num : (1:ℝ)/32 ≤ 1/8)) hw
    (by linarith only [hd'])
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at hl
  change |(u-1)/2 - h*(G⁻¹*D).trace/4| ≤ _ at hl
  change |(u-1)/2| ≤ _ at hu
  have hb : 1/2 ≤ u := by linarith only [abs_le.mp hu,hd']
  refine ⟨fun i j => ?_,fun i j => ?_,?_,hb,?_⟩
  · rw [Matrix.add_apply,add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add (hG i j) (hw i j)).trans
      (by linarith only [hd']))
  · simp only [Matrix.add_apply,Matrix.smul_apply,hr i j,hs i j]
  · have hp : 0 < u := by linarith only [hb]
    exact (div_pos_iff_of_pos_right hg).mp hp
  · have hp : 0 < u := by linarith only [hb]
    have hv : (u-1)^2/u ≤ 2592*d^2 := by
      rw [div_le_iff₀ hp]
      have he := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs] at he
      linarith only [he,mul_le_mul_of_nonneg_right hb (sq_nonneg d)]
    change |1/u - (1-h*(G⁻¹*D).trace/2)| ≤ _
    rw [show 1/u - (1-h*(G⁻¹*D).trace/2) =
      (u-1)^2/u-2*((u-1)/2 - h*(G⁻¹*D).trace/4) by field_simp; ring]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hl,hv,sq_nonneg d,
      show 0 ≤ (u-1)^2/u by positivity]

theorem perturbed_sum (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/32))
    (hs : ∀ i j, G i j = G j i) (hD : ∀ i j, |D i j| ≤ 2)
    (hr : ∀ i j, D i j = D j i) (hd : 0 < d) (hd' : d ≤ 1/128) (hh : |h| ≤ d)
    (ht : 0 < t) (hv : 0 < v) (hu : t*v ≤ d^4) :
    Summable (gauss (G+h • D) t v) ∧
    |wt G t * (∑' k, gauss (G+h • D) t v k) - (1-h*(G⁻¹*D).trace/2)*(κ/v^2)| ≤
      11000*d^2*(κ/v^2) := by
  let H := G+h • D
  let u := Real.sqrt H.det/Real.sqrt G.det
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := displaced hg hG hs hD hr hd' hh
  have hp : 0 < u := by linarith only [h₄]
  have hw : 1/u ≤ 2 := (div_le_iff₀ hp).mpr (by linarith only [h₄])
  have hx : d^2 ≤ 1/4096 :=
    (pow_le_pow_left₀ hd.le hd' 2).trans (by norm_num)
  have he := calibration h₃ h₁ h₂ ht hv (sq_pos_of_pos hd) hx
    (by rwa [← pow_mul])
  have hf : 0 < κ/v^2 := by have := κ_pos; positivity
  have hz : wt G t = 1/u*wt H t := by
    change 0 < Real.sqrt H.det at h₃
    unfold wt u
    field_simp
    ring
  refine ⟨gaussian_sum h₃ h₁ h₂ ht hv,?_⟩
  rw [hz,mul_assoc]
  change |1/u*total H t v - (1-h*(G⁻¹*D).trace/2)*(κ/v^2)| ≤ _
  rw [show 1/u*total H t v - (1-h*(G⁻¹*D).trace/2)*(κ/v^2) =
      1/u*(total H t v-κ/v^2)+(1/u-(1-h*(G⁻¹*D).trace/2))*(κ/v^2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 1/u),abs_mul,abs_of_pos hf]
  change |total H t v-κ/v^2| ≤ _ at he
  change |1/u-(1-h*(G⁻¹*D).trace/2)| ≤ _ at h₅
  have ha := mul_le_mul hw he (abs_nonneg _) (by norm_num)
  linarith only [ha,mul_le_mul_of_nonneg_right h₅ hf.le,mul_nonneg (sq_nonneg d) hf.le]

end Critical.TwoLoop.Quadrature

