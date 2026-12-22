import PaperAlignment.AmplitudeEnd

/-! Absorption at the initial boundary. Carrying the initial small
multiple of P through the recursions is sufficient. There is no need
to lose a factor counting the number of blocks. -/
noncomputable section
namespace Critical.Tangent.Blocks
open Finset
set_option maxHeartbeats 850000

variable {p : Budget} {s : Series} {L μ t u : ℝ} (h : Blocks p s L μ t u)
  (z : AxisEnd p s)
include h z

theorem axis_v_bound (i : ℕ) (hi : i ≤ p.J) :
    |s.v i| ≤ 2*p.A*(9*p.A*p.g^3*height p s L μ t u +
      p.ε*p.g^2*expense μ t u)*p.W i := by
  have ha := p.positive
  have hg := p.coupling
  have hh := h.positive
  have he := p.initial
  have hP := expense_nonneg μ t u
  let K := 9*p.A*p.g^3*height p s L μ t u+p.ε*p.g^2*expense μ t u
  have hk : 0 ≤ K := by unfold K; positivity
  have hu := p.backward (fun j => |s.v j|) (mul_nonneg ha.le hk) (by simp [z.v]) (by
    intro j hj
    have hw := p.weight j hj.le
    have h₀ := h.nonneg j hj.le
    have he' := h.axis_mz_bound z j hj.le
    have hc : |s.v j| ≤ |s.v (j+1)| + |s.v j-s.v (j+1)| := by
      have hy := abs_add_le (s.v (j+1)) (s.v j-s.v (j+1))
      rwa [show s.v (j+1)+(s.v j-s.v (j+1)) = s.v j by ring] at hy
    have hj' : |s.v j-s.v (j+1)| ≤ p.A*(s.U j +
        p.g^3*(p.W j*height p s L μ t u) + p.g^2*(|s.m j|+|s.z j|+s.F j)) :=
      (h.cov j hj).trans (mul_le_mul_of_nonneg_right p.enlarge
        (add_nonneg (add_nonneg h₀.2.1 (by positivity))
          (mul_nonneg (sq_nonneg _) (add_nonneg (by positivity) h₀.2.2))))
    refine hc.trans (add_le_add le_rfl (hj'.trans ?_))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add he' (h.f_bound j hj.le)) (sq_nonneg p.g)
    have h₂ := mul_le_mul_of_nonneg_right p.large
      (show 0 ≤ p.g^3*(p.W j*height p s L μ t u) by positivity)
    unfold K
    linarith only [h.u_bound j hj.le,h₁,h₂]) i hi
  exact hu.trans_eq (by unfold K; ring)

private theorem axis_side_start :
    |μ|+|u| ≤ 5*p.A*p.g*height p s L μ t u+2*p.ε*expense μ t u := by
  have hm : |μ| ≤ |s.m 0+μ| + |s.m 0| := by
    simpa only [add_sub_cancel_left] using abs_sub (s.m 0+μ) (s.m 0)
  have hu : |u| ≤ |s.z 0|+|s.z 0-u| := by
    simpa only [sub_sub_cancel] using abs_sub (s.z 0) (s.z 0-u)
  have hz := h.axis_mz_bound z 0 (Nat.zero_le _)
  rw [p.origin] at hz
  have hl := mul_le_mul_of_nonneg_left h.base (mul_pos p.positive p.coupling).le
  linarith only [hm,hu,hz,hl,h.mass,h.field,(h.nonneg 0 (Nat.zero_le _)).2.2]

omit z in
private theorem axis_clock_start :
    p.g*|t| ≤ |s.v 0| + p.ε*p.g*|t| + p.C*p.g^2*expense μ t u := by
  have hh : p.g*|t| ≤ |s.v 0| + |s.v 0-p.g*t| := by
    simpa only [sub_sub_cancel,abs_mul,abs_of_pos p.coupling] using abs_sub
      (s.v 0) (s.v 0-p.g*t)
  have hu : |μ|+|u| ≤ expense μ t u :=
    add_le_add (le_add_of_nonneg_right (abs_nonneg _)) le_rfl
  have hc := mul_le_mul_of_nonneg_left hu (mul_nonneg p.constant (sq_nonneg p.g))
  linarith only [hh,h.variance,hc]

private theorem axis_t_basic :
    |t| ≤ 18*p.A^2*p.g^2*height p s L μ t u +
      (3*p.ε+p.C*p.g)*expense μ t u := by
  have hv := h.axis_v_bound z 0 (Nat.zero_le _)
  rw [p.origin] at hv
  have hp := expense_nonneg μ t u
  have ht : |t| ≤ expense μ t u := (le_add_of_nonneg_left (abs_nonneg μ)).trans
    (le_add_of_nonneg_right (abs_nonneg u))
  have he := p.initial
  have hg := p.coupling
  have h₁ := mul_le_mul_of_nonneg_left ht (mul_nonneg he hg.le)
  have h₂ := mul_le_mul_of_nonneg_right p.unit (show 0 ≤ p.ε*p.g*expense μ t u by positivity)
  apply le_of_mul_le_mul_left _ hg
  linarith only [hv,h.axis_clock_start,h₁,h₂]

theorem axis_budget :
    expense μ t u ≤ 46*p.A*p.g*height p s L μ t u := by
  have hh := h.positive
  have hp := expense_nonneg μ t u
  have h₀ := mul_le_mul_of_nonneg_right p.unit
    (mul_nonneg (mul_pos p.positive p.coupling).le hh)
  have h₁ := mul_le_mul_of_nonneg_right p.perturb hp
  have h₂ : expense μ t u = (|μ|+|u|) + |t| := by unfold expense; ring
  linarith only [h.axis_side_start z,h.axis_t_basic z,h₀,h₁,h₂]

theorem axis_f_tight (i : ℕ) (hi : i ≤ p.J) :
    s.F i ≤ 48*p.A*p.g*height p s L μ t u*p.W i := by
  have hh := mul_le_mul_of_nonneg_right (show p.ε ≤ 1 by linarith only [p.eps])
    (expense_nonneg μ t u)
  exact (h.f_bound i hi).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hh,h.axis_budget z]) (p.weight i hi).le)

theorem axis_v_tight (i : ℕ) (hi : i ≤ p.J) :
    |s.v i| ≤ 110*p.A^2*p.g^3*height p s L μ t u*p.W i := by
  have hh := mul_le_mul_of_nonneg_right (show p.ε ≤ 1 by linarith only [p.eps])
    (expense_nonneg μ t u)
  have hu : p.ε*expense μ t u ≤ 46*p.A*p.g*height p s L μ t u := by
    linarith only [hh,h.axis_budget z]
  have ha := p.positive
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ p.A*p.g^2 by positivity)
  exact (h.axis_v_bound z i hi).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hv]) (p.weight i hi).le)

theorem axis_t_tight :
    |t| ≤ (220+92*p.C)*p.A^2*p.g^2*height p s L μ t u := by
  have hg := p.coupling
  have hv := h.axis_v_tight z 0 (Nat.zero_le _)
  rw [p.origin] at hv
  have ht := mul_le_mul_of_nonneg_right p.eps (mul_nonneg hg.le (abs_nonneg t))
  have hx := mul_le_mul_of_nonneg_left (h.axis_budget z) (mul_nonneg p.constant (sq_nonneg p.g))
  have h₀ := mul_le_mul_of_nonneg_left p.large
    (mul_nonneg p.constant (mul_nonneg p.positive.le
      (mul_nonneg (pow_nonneg hg.le 3) h.positive)))
  apply le_of_mul_le_mul_left _ hg
  linarith only [h.axis_clock_start,hv,ht,hx,h₀]

end Critical.Tangent.Blocks
