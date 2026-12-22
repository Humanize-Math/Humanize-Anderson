import Critical.TangentFlatSteps

noncomputable section
namespace Critical.Tangent.Match.Readings
open Filter Set Topology
set_option maxHeartbeats 360000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Budget} {r : Readings E} {U μ M a w : ℝ} {x : Velocity E}

theorem stationary (p : Budget) (x : Velocity E) (hx : x.1 = 0) (a w : ℝ) :
    trial a w p.g (0,x.2.1,x.2.2.1/p.g,x.2.2.2) = x := by
  apply Prod.ext hx.symm
  apply Prod.ext
  · change 0*a + x.2.1 = x.2.1
    ring
  exact Prod.ext (by
    change 0*w + p.g*(x.2.2.1/p.g) = x.2.2.1
    rw [zero_mul,zero_add,mul_div_cancel₀ _ p.coupling.ne']) rfl

theorem Initial.stationary_mass (h : r.Initial p M a w) (hx : x.1 = 0) :
    |r.m 0 x+x.2.1| ≤ p.ε*expense x.2.1 (x.2.2.1/p.g) ‖x.2.2.2‖ := by
  let d : Data E := (x.2.1,x.2.2.1/p.g,x.2.2.2)
  have he : |r.m 0 (trial a w p.g (0,d)) + d.1| ≤ p.ε * expense d.1 d.2.1 ‖d.2.2‖ := by
    rw [Match.split,zero_mul,zero_add,expense,abs_norm]
    have hh := sum_bounds (v := d.1) (t := d.2.1) h.partials.scalar h.partials.noise
      (h.partials.matrix d.2.2)
    exact (le_of_eq (congrArg abs (by ring))).trans (hh.trans_eq (by ring))
  rw [show trial a w p.g (0,d) = x from stationary p x hx a w] at he
  exact he

theorem FlatSteps.control (h : r.FlatSteps p x U)
    (hi : r.Initial p M a w) (hx : x.1 = 0)
    (he : 100*p.C*p.ε ≤ 1) (hu : |x.2.2.1/p.g| + ‖x.2.2.2‖ ≤ U) :
    |x.2.1| + (r.series x).largest p.J ≤ (2*p.C+1)*U := by
  let d : Data E := (x.2.1,x.2.2.1/p.g,x.2.2.2)
  have hd : expense d.1 d.2.1 ‖d.2.2‖ ≤ U+|x.2.1| := by
    simp only [d,expense,abs_norm]
    linarith only [hu]
  have hs : p.ε*expense d.1 d.2.1 ‖d.2.2‖ ≤ p.slack (r.flatHeight p x U) := by
    have hc := zero_lt_one.trans_le h.size
    refine (mul_le_mul_of_nonneg_left (hd.trans h.lower) p.initial).trans ?_
    apply (le_div_iff₀ (by positivity : 0 < 100*p.C)).mpr
    linarith only [mul_le_mul_of_nonneg_right he h.nonneg]
  have hsmall : p.ε*expense d.1 d.2.1 ‖d.2.2‖ ≤
      p.slack (r.flatHeight p x U)+(U+|x.2.1|)/20 :=
    hs.trans (le_add_of_nonneg_right (div_nonneg (add_nonneg h.input (abs_nonneg _)) (by norm_num)))
  have hm := hi.stationary_mass hx
  have hh : trial a w p.g (0,d) = x := stationary p x hx a w
  have hz := hi.mean (0,d)
  have hp := hi.point (0,d)
  dsimp only [Readings.size] at hp hz
  rw [hh,abs_zero,zero_mul,zero_add] at hp
  rw [hh,abs_zero,zero_mul,mul_zero,zero_add] at hz
  exact (h.flat (hp.trans (mul_le_mul_of_nonneg_left hd p.constant))
    (hm.trans hsmall) ((le_add_of_nonneg_left (norm_nonneg _)).trans (hz.trans hsmall))).absorb

end Critical.Tangent.Match.Readings
