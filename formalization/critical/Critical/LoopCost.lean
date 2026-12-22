import Critical.LoopGaussian

/-! Estimates for the diagonal trace and for each individual
cosine probe, including the two-coordinate probes. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}

theorem Near.cost (h : Near η x A B y a b) (ht : 0 ≤ t) (hb : b ≤ 128*t) :
    |centered x A B - curvature y a b| ≤ 200000*t*(Real.sqrt t+η) := by
  have he := h.scale
  have hu : B ≤ 256*t := by linarith only [h.axes.2.1,hb]
  have hs := central_heat ht h.axes.1 hu h.positive
  refine (abs_sub_le _ (curvature x A B) _).trans ?_
  linarith only [hs,h.curvature_cost,mul_le_mul_of_nonneg_left hb he,mul_nonneg ht he,
    mul_nonneg ht (Real.sqrt_nonneg t)]

theorem curvature_small (hb : 0 ≤ B) (h : ∀ u, 0 ≤ poly x A B u) :
    |curvature x A B| ≤ 4*B := by
  have hx : 0 ≤ x := by simpa [poly] using h 0
  have hh : |2*B-A^2| ≤ 4*B*(1+x) := by
    have hl := discriminant (x := x) (A := A) (B := B) h
    rw [abs_le]
    constructor <;> linarith only [hb,mul_nonneg hb hx,sq_nonneg A,hl]
  rw [curvature,abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (by linarith only [Real.add_one_le_exp x]) (by positivity))

theorem Near.small_cost (h : Near η x A B y a b) (hb : b ≤ 128*t) :
    |centered x A B| ≤ 1024*t := by
  obtain ⟨u,_,he⟩ := middle (heat_deriv x A B) (heat_second x A B)
  simp only [poly,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),
    one_pow,mul_one,mul_neg_one,neg_one_sq,← sub_eq_add_neg] at he
  have hi : centered x A B = curvature (poly x A B u) (slope A B u) B := by
    unfold centered poly
    linarith only [he]
  rw [hi]
  refine (curvature_small h.axes.1 ?_).trans (by linarith only [h.axes.2.1,hb])
  intro z
  convert h.positive (u+z) using 1
  unfold poly slope
  ring

end Critical.TwoLoop.Return.Difference
