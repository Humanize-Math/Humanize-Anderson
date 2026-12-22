import Critical.TangentFlatBudget

/-! The estimates for a tangent at fixed length use the original block
inequalities with a constant height. Only the mass has a terminal
constraint. Kinetic and covariance estimates are needed on the grid. -/
noncomputable section
namespace Critical.Tangent.Match.Readings
open Filter Set Topology
set_option maxHeartbeats 360000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Budget} {r : Readings E} {U μ M a w : ℝ} {x : Velocity E}

def flatHeight (r : Readings E) (p : Budget) (x : Velocity E) (U : ℝ) :=
  (r.series x).total p.J U x.2.1

/-- At fixed cutoff the kinetic and covariance coordinates have direct
bounds. The scalar, projected mean and point recursions suffice. -/
structure StationaryStep (r : Readings E) (p : Budget) (x : Velocity E) (H : ℝ) (i : ℕ) :
    Prop where
  mass : |r.m i x - p.d i*r.m (i+1) x| ≤ p.a*p.g*H
  mean : r.F (i+1) x ≤ p.C*p.d i*r.F i x + p.a*p.g*H
  point : r.D (i+1) x ≤ p.R*(p.b*r.D i x + |r.b i x|/p.g) +
    p.C*(|r.m (i+1) x|+‖r.z (i+1) x‖+p.d i*r.F i x) + p.a*p.ζ*H

theorem Step.stationary {H : ℝ} {i : ℕ} (h : r.Step p x H i) :
    r.StationaryStep p x H i := ⟨h.mass,h.mean,h.point⟩

structure FlatSteps (r : Readings E) (p : Budget) (x : Velocity E) (U : ℝ) : Prop where
  size : 1 ≤ p.C
  input : 0 ≤ U
  pos : 0 ≤ r.D 0 x
  remainder : ∀ i < p.J, 0 ≤ r.F i x
  target : |r.m p.J x| ≤ p.slack (r.flatHeight p x U)
  steps : ∀ i < p.J, r.StationaryStep p x (r.flatHeight p x U) i
  kinetic : ∀ i ≤ p.J, ‖r.z i x‖ ≤ U+p.slack (r.flatHeight p x U)
  covariance : ∀ i < p.J, p.R*(|r.b i x|/p.g) ≤ p.slack (r.flatHeight p x U)

namespace FlatSteps
variable (h : r.FlatSteps p x U)
include h

theorem lower : U + |x.2.1| ≤ r.flatHeight p x U := by
  exact le_add_of_nonneg_right (h.pos.trans ((r.series x).le_largest (Nat.zero_le p.J)))

theorem nonneg : 0 ≤ r.flatHeight p x U :=
  (add_nonneg h.input (abs_nonneg _)).trans h.lower

theorem flat (hD : r.D 0 x ≤ p.C*(U+|x.2.1|))
    (hm : |r.m 0 x+x.2.1| ≤ p.slack (r.flatHeight p x U)+(U+|x.2.1|)/20)
    (hf : r.F 0 x ≤ p.slack (r.flatHeight p x U)+(U+|x.2.1|)/20) :
    (r.series x).Flat p.J p.C U x.2.1 (p.slack (r.flatHeight p x U)) := by
  have hc := zero_lt_one.trans_le h.size
  have hε := p.flat_forcing h.size h.nonneg
  refine ⟨h.size,h.input,div_nonneg h.nonneg (by positivity),(p.slack_cost h.size).le,
    ⟨h.pos,hD⟩,hm,hf,h.target,?_,?_,?_,?_⟩
  · intro i hi
    have hu := abs_sub_abs_le_abs_sub (r.m i x) (p.d i*r.m (i+1) x)
    rw [abs_mul,abs_of_nonneg (p.scale i hi).1] at hu
    change |r.m i x| ≤ |r.m (i+1) x|/2 + _
    linarith only [hu,(h.steps i hi).mass,hε,
      mul_le_mul_of_nonneg_right (p.flat_scale h.size hi).1 (abs_nonneg (r.m (i+1) x))]
  · intro i hi
    change r.F (i+1) x ≤ r.F i x/2 + _
    linarith only [(h.steps i hi).mean,hε,
      mul_le_mul_of_nonneg_right (p.flat_scale h.size hi).2 (h.remainder i hi)]
  · intro i hi
    simpa only [series,abs_norm] using h.kinetic i hi
  intro i hi
  have hd : r.D i x ≤ r.flatHeight p x U :=
    ((r.series x).le_largest hi.le).trans (le_add_of_nonneg_left
      (add_nonneg h.input (abs_nonneg _)))
  simp only [series,abs_norm]
  have hh := p.flat_price (m := r.m (i+1) x) (z := ‖r.z (i+1) x‖)
    hi h.nonneg hd (h.remainder i hi) (h.covariance i hi)
  simp only [abs_norm] at hh
  exact (h.steps i hi).point.trans hh

end FlatSteps

end Critical.Tangent.Match.Readings
