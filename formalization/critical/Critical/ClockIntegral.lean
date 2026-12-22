import Critical.Endpoint

/-!
# Integrated two-loop clock errors

Both exponential envelopes are tied to the ends of the entire run. Their
primitive telescopes across insertions even when an arc has length zero.
-/

noncomputable section
namespace Critical.TwoLoop
open Set MeasureTheory

namespace Run

variable (r : Run)

/-- The jumps paid on the two sides of one smooth arc. -/
def jump (j : ℕ) : ℝ :=
  |r.value (j+1) - (r.p j).hi| + |(r.p j).lo - r.value j|

theorem jumps_of_endpoints {J : ℝ} (a b : ℕ → ℝ)
    (ha : ∀ j < r.n, |(r.p j).lo - r.value j| ≤ a j)
    (hb : ∀ j < r.n, |r.value (j+1) - (r.p j).hi| ≤ b j)
    (hs : (∑ j ∈ Finset.range r.n, (a j + b j)) ≤ J) :
    (∑ j ∈ Finset.range r.n, r.jump j) ≤ J := by
  refine (Finset.sum_le_sum ?_).trans hs
  intro j hj
  rw [jump,add_comm]
  exact add_le_add (ha j (Finset.mem_range.mp hj)) (hb j (Finset.mem_range.mp hj))

/-- A list of instantaneous changes at the same log radius. -/
structure Insertions (x y : ℝ) where
  n : ℕ
  z : ℕ → ℝ
  start : z 0 = x
  stop : z n = y
  e : ℕ → ℝ
  step : ∀ i < n, |z (i+1) - z i| ≤ e i

def Insertions.cost {x y : ℝ} (p : Insertions x y) : ℝ := ∑ i ∈ Finset.range p.n, p.e i

theorem Insertions.bound {x y : ℝ} (p : Insertions x y) : |y-x| ≤ p.cost := by
  have he := Finset.sum_range_sub p.z p.n
  rw [p.start,p.stop] at he
  rw [← he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => p.step i (Finset.mem_range.mp hi))

theorem jumps_of_insertions {J : ℝ}
    (a : ∀ j, Insertions (r.value j) (r.p j).lo)
    (b : ∀ j, Insertions (r.p j).hi (r.value (j+1)))
    (hs : (∑ j ∈ Finset.range r.n, ((a j).cost + (b j).cost)) ≤ J) :
    (∑ j ∈ Finset.range r.n, r.jump j) ≤ J :=
  r.jumps_of_endpoints _ _ (fun j _ => (a j).bound) (fun j _ => (b j).bound) hs

/-- A constant bulk bound, two decaying endpoint terms and a separate jump sum. -/
structure Decay (r : Run) (A L R ω J : ℝ) : Prop where
  left : 0 ≤ L
  right : 0 ≤ R
  positive : 0 < ω
  error : ∀ j < r.n, ∀ t ∈ Icc (r.p j).a (r.p j).d,
    3*((r.p j).C*(r.p j).B t)^2 +
      |betaError (r.p j).i ((r.p j).E t) ((r.p j).F t)| ≤
        A + L*Real.exp (-ω*(t-r.time 0)) + R*Real.exp (-ω*(r.time r.n-t))
  jumps : (∑ j ∈ Finset.range r.n, r.jump j) ≤ J

private def envelope (A L R ω t : ℝ) : ℝ :=
  A + L*Real.exp (-ω*(t-r.time 0)) + R*Real.exp (-ω*(r.time r.n-t))

private def primitive (A L R ω t : ℝ) : ℝ :=
  A*t - (L/ω)*Real.exp (-ω*(t-r.time 0)) + (R/ω)*Real.exp (-ω*(r.time r.n-t))

private theorem primitive_deriv (A L R : ℝ) {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    HasDerivAt (r.primitive A L R ω) (r.envelope A L R ω t) t := by
  have ha := (hasDerivAt_id' t).const_mul A
  have hl := (((hasDerivAt_id' t).sub_const (r.time 0)).const_mul (-ω)).exp
  have hr := (((hasDerivAt_id' t).const_sub (r.time r.n)).const_mul (-ω)).exp
  convert (ha.sub (hl.const_mul (L/ω))).add (hr.const_mul (R/ω)) using 1
  unfold envelope
  field_simp
  ring

namespace Decay

variable {r : Run} {A L R ω J : ℝ} (h : r.Decay A L R ω J)

include h in
private theorem arc (j : ℕ) (hj : j < r.n) :
    (r.p j).cost ≤ r.primitive A L R ω (r.time (j+1)) - r.primitive A L R ω (r.time j) := by
  let p := r.p j
  have hc : Continuous (r.envelope A L R ω) := by
    unfold envelope
    fun_prop
  have hi := hc.intervalIntegrable p.a p.d (μ := volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => r.primitive_deriv A L R h.positive t) hi
  have hB := HasDerivAt.continuousOn p.varDiff
  have hg : ContinuousOn (fun t => 3*(p.C*p.B t)^2 + |betaError p.i (p.E t) (p.F t)|)
      (Icc p.a p.d) :=
    (continuousOn_const.mul ((continuousOn_const.mul hB).pow 2)).add p.cont.abs
  obtain ⟨ha,hd⟩ := r.joins j hj
  rw [← ha,← hd,← he]
  exact intervalIntegral.integral_mono_on p.ordered
    (hg.intervalIntegrable_of_Icc p.ordered) hi (h.error j hj)

include h in
/-- Use one primitive across all arcs, paying each endpoint envelope only once. -/
theorem total : r.total ≤ J + (r.time r.n-r.time 0)*A + (L+R)/ω := by
  let f := fun j => r.primitive A L R ω (r.time j)
  have hs : r.total ≤ ∑ j ∈ Finset.range r.n, (r.jump j + (f (j+1) - f j)) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    unfold charge jump
    rw [add_right_comm]
    exact add_le_add le_rfl (h.arc j (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib,Finset.sum_range_sub f] at hs
  refine hs.trans ((add_le_add h.jumps le_rfl).trans ?_)
  have hl := mul_nonneg (div_nonneg h.left h.positive.le)
    (Real.exp_pos (-ω*(r.time r.n-r.time 0))).le
  have hr := mul_nonneg (div_nonneg h.right h.positive.le)
    (Real.exp_pos (-ω*(r.time r.n-r.time 0))).le
  unfold f primitive
  simp only [sub_self,mul_zero,Real.exp_zero,mul_one,add_div]
  linarith only [hl,hr]

end Decay
end Run
end Critical.TwoLoop

