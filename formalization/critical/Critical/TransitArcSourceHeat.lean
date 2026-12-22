import Critical.TransitArcSourceSplit

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

theorem trace_bound {F : I → ℂ} {X : ℂ} {D : ℝ} (hd : 0 ≤ D)
    (hs : HasSum (fun l => coeff a t l * F l) X)
    (hf : ∀ l, damping (radiusTime t) l * ‖F l‖ ≤ D * weight (radiusTime t) l) :
    ‖X‖ ≤ 128*Stay.traceMass*D := by
  refine le_of_tendsto hs.norm (.of_forall ?_)
  intro u
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Stencil.heat_sum a t u) hd))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul,coeff,Complex.norm_real,Real.norm_of_nonneg (multiplier_pos a t l).le,
    mul_assoc (multiplier a t l / _),div_mul_eq_mul_div,le_div_iff₀ (damping_pos _ _)]
  rw [mul_assoc,mul_comm ‖F l‖,mul_comm (weight _ _)]
  exact mul_le_mul_of_nonneg_left (hf l) (multiplier_pos _ _ _).le

theorem Series.even_change {d : ℂ} {k : I} {D E : ℝ}
    (h : Series μ a t V) (hd : 0 ≤ D)
    (he : ‖edge μ a t V d k‖ ≤ E) (he' : ‖edge μ a t V d (-k)‖ ≤ E)
    (hf : ∀ l, damping (radiusTime t) l *
      ‖gap μ a t V d k l + gap μ a t V d (-k) l‖ ≤ D * weight (radiusTime t) l) :
    ‖change μ a t V d k + change μ a t V d (-k)‖ ≤ 128*Stay.traceMass*D + 2*E := by
  have hh := (h.split d k).add (h.split d (-k))
  simp only [← mul_add] at hh
  have hg := trace_bound hd hh hf
  rw [show change μ a t V d k + change μ a t V d (-k) =
      (change μ a t V d k - edge μ a t V d k +
       (change μ a t V d (-k) - edge μ a t V d (-k))) +
      (edge μ a t V d k + edge μ a t V d (-k)) by ring]
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add hg ((norm_add_le _ _).trans (add_le_add he he')))

end Critical.Tangent.Cubic.Feed
