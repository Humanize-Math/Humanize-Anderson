import PaperAlignment.AmplitudeAbsorb
import Critical.TangentVelocity

/-! Uniform tangent axis_decay after imposing the three terminal conditions.
The argument uses a maximum over the actual finite set of blocks,
without removing a terminal or initial partial block. -/
noncomputable section
namespace Critical.Tangent.Blocks
open Finset
set_option maxHeartbeats 850000

variable {p : Budget} {s : Series} {L μ t u : ℝ} (h : Blocks p s L μ t u)
  (z : AxisEnd p s)
include h z

theorem axis_internal (i : ℕ) (hi : i < p.J) :
    s.D (i+1) ≤ height p s L μ t u/2 * p.W (i+1) := by
  let H := height p s L μ t u
  have hh : 0 ≤ H := h.positive
  have hw := (p.weight i hi.le).le
  have hh' : peak p s ≤ H := le_add_of_nonneg_left (add_nonneg h.input
    (expense_nonneg _ _ _))
  have hD : s.D i ≤ H*p.W i := (le_peak _ hi.le).trans (mul_le_mul_of_nonneg_right hh' hw)
  have hv : |s.v i|/p.g ≤ 110*p.A^2*p.g^2*H*p.W i := by
    exact (div_le_iff₀ p.coupling).mpr ((h.axis_v_tight z i hi.le).trans_eq (by unfold H; ring))
  have hs : p.W (i+1) ≤ p.W i := by
    linarith only [p.shrink i hi,p.weight (i+1) hi]
  have hm := (h.axis_mz_bound z (i+1) hi).trans (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.positive.le) p.coupling.le)
      h.positive))
  have hr := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hD p.step) hv) p.loss
  have hc := mul_le_mul_of_nonneg_left
    (add_le_add hm (mul_le_mul_of_nonneg_left (h.axis_f_tight z i hi.le) (p.scale i hi).1)) p.constant
  have hk := mul_le_mul_of_nonneg_right (p.contract i hi) hh
  unfold H at *
  linarith only [h.move i hi,hr,hc,hk]

theorem axis_height_initial :
    height p s L μ t u ≤ 2*(1+p.C)*(L+expense μ t u) := by
  have hi := add_nonneg h.input (expense_nonneg μ t u)
  have hl := mul_nonneg p.constant hi
  have hh : peak p s ≤ p.C*(L + expense μ t u) + height p s L μ t u/2 := by
    unfold peak
    apply Finset.sup'_le
    intro i hi'
    have h₀ := Nat.lt_succ.mp (mem_range.mp hi')
    apply (div_le_iff₀ (p.weight i h₀)).mpr
    cases i with
    | zero =>
      rw [p.origin,mul_one]
      exact h.first.trans (le_add_of_nonneg_right (div_nonneg h.positive (by norm_num)))
    | succ i =>
      exact (h.axis_internal z i h₀).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hl) (p.weight _ h₀).le)
  unfold height at *
  linarith only [hh]

theorem axis_height_control :
    height p s L μ t u ≤ 4*(1+p.C)*L := by
  have hs := mul_le_mul_of_nonneg_right p.absorb h.positive
  have hc := mul_le_mul_of_nonneg_left (h.axis_budget z) (add_nonneg zero_le_one p.constant)
  linarith only [hs,hc,h.axis_height_initial z]

theorem axis_decay (i : ℕ) (hi : i ≤ p.J) :
    s.D i ≤ 4*(1+p.C)*L*p.W i := by
  have he : peak p s ≤ height p s L μ t u :=
    le_add_of_nonneg_left (add_nonneg h.input (expense_nonneg μ t u))
  exact (le_peak i hi).trans (mul_le_mul_of_nonneg_right
    (he.trans (h.axis_height_control z)) (p.weight _ hi).le)

theorem axis_all_coordinates :
    expense μ t u ≤ 184*(1+p.C)*p.A*p.g*L := by
  have hep := mul_le_mul_of_nonneg_left (h.axis_height_control z)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 46) p.positive.le) p.coupling.le)
  exact (h.axis_budget z).trans (hep.trans_eq (by ring))

theorem axis_clock_coordinate :
    |t| ≤ (220+92*p.C)*p.A^2*p.g^2*(4*(1+p.C)*L) := by
  have hc := p.constant
  exact (h.axis_t_tight z).trans (mul_le_mul_of_nonneg_left (h.axis_height_control z) (by positivity))

theorem axis_trivial (hL : L = 0) : μ = 0 ∧ t = 0 ∧ u = 0 := by
  have he := h.axis_all_coordinates z
  rw [hL,mul_zero,expense] at he
  refine ⟨?_,?_,?_⟩ <;> apply abs_nonpos_iff.mp <;>
    linarith only [he,abs_nonneg μ,abs_nonneg t,abs_nonneg u]

end Critical.Tangent.Blocks

namespace Critical.Tangent
variable {p : Budget} {n : ℝ}


theorem Blocks.axis_velocity {μ t u flat d : ℝ} {s : Series}
    (h : Blocks p s (p.g*n^(-1/50:ℝ)) μ t u) (z : AxisEnd p s)
    (hn : 1 ≤ n) (ha : p.A^10 ≤ n^(1/200:ℝ))
    (hf : |flat + d*(p.g^2)^2| ≤ p.C*(p.g^2)^2*n^(-1/50:ℝ)) :
    |flat + p.g*t + d*(p.g^2)^2| ≤ cost p.C*(p.g^2)^2*n^(-1/200:ℝ) ∧
    |u| ≤ 184*(1+p.C)*p.g^2*n^(-1/200:ℝ) ∧
    s.D p.J ≤ 4*(1+p.C)*(p.g*n^(-1/50:ℝ))*p.W p.J := by
  obtain ⟨h₁,h₂⟩ := Budget.attenuate hn ha
  have hc := p.constant
  have hg := p.coupling
  refine ⟨?_,?_,h.axis_decay z _ le_rfl⟩
  · have hs := mul_le_mul_of_nonneg_left (h.axis_clock_coordinate z) hg.le
    have hu := mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ (220+92*p.C)*(4*(1+p.C))*(p.g^2)^2)
    have hv := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1/50:ℝ) ≤ -1/200))
      (by positivity : 0 ≤ p.C*(p.g^2)^2)
    rw [add_right_comm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hg,cost]
    linarith only [hs,hf,hu,hv]
  · have hu := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 184*(1+p.C)*p.g^2)
    have he := h.axis_all_coordinates z
    unfold expense at he
    linarith only [he,hu,abs_nonneg μ,abs_nonneg t]

end Critical.Tangent
