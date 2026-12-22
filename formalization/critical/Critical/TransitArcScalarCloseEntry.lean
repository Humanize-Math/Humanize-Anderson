import Critical.TransitArcScalarPayments

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


variable {A B' D E W R p q : ℝ} {w z u u' v₁ v₁' : ℂ}

/-- The external heat weight stays on the actual column. -/
structure CloseEntry (p A D : ℝ) (u u' : ℂ) : Prop where
  nonneg : 0 ≤ p
  upper : p ≤ 1
  actual : p*‖u‖ ≤ A
  model : ‖u'‖ ≤ A
  error : p*‖u-u'‖ ≤ D

theorem CloseEntry.product (h : CloseEntry p A D u u') (g : CloseEntry q B' E v₁ v₁')
    (hw : 0 ≤ W) (hz : 0 ≤ R) (hc : ‖w‖ ≤ 2*W*(p*q)) (hd : ‖w-z‖ ≤ W*R) :
    ‖w*(u*v₁) - z*(u'*v₁')‖ ≤ W*(2*(D*B'+A*E)+R*(A*B')) := by
  have ha := (norm_nonneg _).trans h.model
  have hb := (norm_nonneg _).trans g.model
  have hp := h.nonneg
  have hq := g.nonneg
  have he : p*q*‖u*v₁-u'*v₁'‖ ≤ D*B'+A*E := by
    rw [show u*v₁-u'*v₁' = (u-u')*v₁+u'*(v₁-v₁') by ring]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ p*q)).trans ?_
    rw [norm_mul,norm_mul,mul_add]
    refine (add_le_add (le_trans (le_of_eq ?_) (mul_le_mul h.error g.actual
      (by positivity) ((mul_nonneg hp (norm_nonneg _)).trans h.error))) (le_trans
        (le_of_eq ?_) (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) h.upper).trans h.model)
          g.error (by positivity) ha)))
    · ring
    ring
  rw [show w*(u*v₁) - z*(u'*v₁') = w*(u*v₁-u'*v₁') + (w-z)*(u'*v₁') by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul u']
  refine (add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    (mul_le_mul hd (mul_le_mul h.model g.model (norm_nonneg _) ha) (by positivity)
      (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he hw]

end Critical.Tangent.Cubic.Feed.Scalar
