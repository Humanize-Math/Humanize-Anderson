import PaperAlignment.ShapeSolveSystem

/-! The two scalar and ten kinetic directions at a single cutoff. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open Filter Set Topology
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {r : Readings E} {N W R a b M n : ℝ} {H : E} {p : Budget}

/-- The correction is small compared with the matrix and covariance scales.
No estimate on the leading shape coefficients is used here. -/
structure Corrected (r : Readings E) (p : Budget) (n a b : ℝ) (H : E) (x : Data E) : Prop where
  endpoint : r.matrix p.J (test p a b H (1,x)) = 0
  scalar : |x.1| ≤ p.g*n^(-1/50:ℝ)
  variance : |p.g*x.2.1| ≤ cost p.C*(p.g^2)^2*n^(-1/200:ℝ)
  kinetic : ‖x.2.2‖ ≤ 184*(1+p.C)*p.g^2*n^(-1/200:ℝ)
  height : height p (r.series (test p a b H (1,x))) (p.g*n^(-1/50:ℝ))
    x.1 x.2.1 ‖x.2.2‖ ≤ 4*(1+p.C)*(p.g*n^(-1/50:ℝ))
  decay : ∀ i ≤ p.J, r.D i (test p a b H (1,x)) ≤ 4*(1+p.C)*(p.g*n^(-1/50:ℝ))*p.W i

theorem Compression.correct [FiniteDimensional ℝ E]
    (h : Compression r p (p.g*n^(-1/50:ℝ)) a b H)
    (hm : r.m 0 (1,a,b,H) = 0) (hv : r.b 0 (1,a,b,H) = 0)
    (hn : 1 ≤ n) (ha : p.A^10 ≤ n^(1/200:ℝ)) :
    ∃! x, Corrected r p n a b H x := by
  obtain ⟨x,hx,hu⟩ := h.solve hm hv
  have hc := h.chain hm hv x
  have hz : Terminal p (r.series (test p a b H (1,x))) :=
    (h.system hm hv).terminal 1 x hx
  have hp := p.constant
  have hg := p.coupling
  have hn' := zero_lt_one.trans_le hn
  have hf : |(0:ℝ)+0*(p.g^2)^2| ≤ p.C*(p.g^2)^2*n^(-1/50:ℝ) := by
    rw [zero_mul,add_zero,abs_zero]
    positivity
  obtain ⟨h₁,h₂,_⟩ := hc.velocity hz hn ha hf
  rw [zero_mul,zero_add,add_zero] at h₁
  rw [abs_norm] at h₂
  refine ⟨x,⟨hx,?_,h₁,h₂,hc.height_control hz,hc.decay hz⟩,fun y hy => hu y hy.endpoint⟩
  have hs := (hc.all_coordinates hz).trans (mul_le_of_le_one_left hc.input p.absorb)
  unfold expense at hs
  linarith only [hs,abs_nonneg x.2.1,abs_nonneg ‖x.2.2‖]

theorem Corrected.refine {x : Data E} (h : Corrected r p n a b H x)
    {G : E} {d : ℝ} (hn : 1 ≤ n)
    (hw : |b + d*(p.g^2)^2| ≤ p.C*(p.g^2)^2*n^(-1/50:ℝ))
    (hH : ‖H+p.g^2 • G‖ ≤ p.C*p.g^2*n^(-1/50:ℝ)) :
    let v := test p a b H (1,x)
    |v.2.2.1+d*(p.g^2)^2| ≤ (p.C+cost p.C)*(p.g^2)^2*n^(-1/200:ℝ) ∧
    ‖v.2.2.2+p.g^2 • G‖ ≤ (p.C+184*(1+p.C))*p.g^2*n^(-1/200:ℝ) := by
  have hn' := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1/50:ℝ) ≤ -1/200)
  have hc := p.constant
  rw [test_coordinates]
  change |b+p.g*x.2.1+d*(p.g^2)^2| ≤ _ ∧ ‖H+x.2.2+p.g^2 • G‖ ≤ _
  rw [add_right_comm,add_right_comm H]
  constructor
  · exact (abs_add_le _ _).trans ((add_le_add (hw.trans
      (mul_le_mul_of_nonneg_left hn' (by positivity))) h.variance).trans_eq (by ring))
  exact (norm_add_le _ _).trans ((add_le_add (hH.trans
    (mul_le_mul_of_nonneg_left hn' (by positivity))) h.kinetic).trans_eq (by ring))

end Critical.Tangent.Match.ShapeSolve
