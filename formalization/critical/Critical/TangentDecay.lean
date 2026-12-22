import Critical.TangentAbsorb

/-! Uniform tangent decay after imposing the three terminal conditions.
The argument uses a maximum over the actual finite set of blocks,
without removing a terminal or initial partial block. -/
noncomputable section
namespace Critical.Tangent.Blocks
open Finset
set_option maxHeartbeats 850000

variable {p : Budget} {s : Series} {L μ t u : ℝ} (h : Blocks p s L μ t u)
  (z : Terminal p s)
include h z

theorem internal (i : ℕ) (hi : i < p.J) :
    s.D (i+1) ≤ height p s L μ t u/2 * p.W (i+1) := by
  let H := height p s L μ t u
  have hh : 0 ≤ H := h.positive
  have hw := (p.weight i hi.le).le
  have hh' : peak p s ≤ H := le_add_of_nonneg_left (add_nonneg h.input
    (expense_nonneg _ _ _))
  have hD : s.D i ≤ H*p.W i := (le_peak _ hi.le).trans (mul_le_mul_of_nonneg_right hh' hw)
  have hv : |s.v i|/p.g ≤ 110*p.A^2*p.g^2*H*p.W i := by
    exact (div_le_iff₀ p.coupling).mpr ((h.v_tight z i hi.le).trans_eq (by unfold H; ring))
  have hs : p.W (i+1) ≤ p.W i := by
    linarith only [p.shrink i hi,p.weight (i+1) hi]
  have hm := (h.mz_bound z (i+1) hi).trans (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.positive.le) p.coupling.le)
      h.positive))
  have hr := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hD p.step) hv) p.loss
  have hc := mul_le_mul_of_nonneg_left
    (add_le_add hm (mul_le_mul_of_nonneg_left (h.f_tight z i hi.le) (p.scale i hi).1)) p.constant
  have hk := mul_le_mul_of_nonneg_right (p.contract i hi) hh
  unfold H at *
  linarith only [h.move i hi,hr,hc,hk]

theorem height_initial :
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
      exact (h.internal z i h₀).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hl) (p.weight _ h₀).le)
  unfold height at *
  linarith only [hh]

theorem height_control :
    height p s L μ t u ≤ 4*(1+p.C)*L := by
  have hs := mul_le_mul_of_nonneg_right p.absorb h.positive
  have hc := mul_le_mul_of_nonneg_left (h.budget z) (add_nonneg zero_le_one p.constant)
  linarith only [hs,hc,h.height_initial z]

theorem decay (i : ℕ) (hi : i ≤ p.J) :
    s.D i ≤ 4*(1+p.C)*L*p.W i := by
  have he : peak p s ≤ height p s L μ t u :=
    le_add_of_nonneg_left (add_nonneg h.input (expense_nonneg μ t u))
  exact (le_peak i hi).trans (mul_le_mul_of_nonneg_right
    (he.trans (h.height_control z)) (p.weight _ hi).le)

theorem all_coordinates :
    expense μ t u ≤ 184*(1+p.C)*p.A*p.g*L := by
  have hep := mul_le_mul_of_nonneg_left (h.height_control z)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 46) p.positive.le) p.coupling.le)
  exact (h.budget z).trans (hep.trans_eq (by ring))

theorem clock_coordinate :
    |t| ≤ (220+92*p.C)*p.A^2*p.g^2*(4*(1+p.C)*L) := by
  have hc := p.constant
  exact (h.t_tight z).trans (mul_le_mul_of_nonneg_left (h.height_control z) (by positivity))

theorem trivial (hL : L = 0) : μ = 0 ∧ t = 0 ∧ u = 0 := by
  have he := h.all_coordinates z
  rw [hL,mul_zero,expense] at he
  refine ⟨?_,?_,?_⟩ <;> apply abs_nonpos_iff.mp <;>
    linarith only [he,abs_nonneg μ,abs_nonneg t,abs_nonneg u]

end Critical.Tangent.Blocks
