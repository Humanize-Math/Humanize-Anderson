import Critical.TransitArcLoopTicket
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)




open Warm (shade shade_pos shade_weight veil veil_pos anySlot slots all_routes)
variable {D g H : ℝ}
local notation "s" => radiusTime t

theorem route_finset (h : Cubic.Pieces μ (anySlot (slots (s) V)) (s) D g H 1)
    (hb : Balanced μ V) (a : RealAxis.HeatSymbol) (k l j : I) (u : Finset I) :
    veil (s) k l j * ‖∑ i ∈ u, coeff a t i * route μ V k l j i‖ ≤ routeCost D g H * s := by
  have ht := pos t
  have hd := h.constant
  have hg := h.coupling
  have hh := h.tangent
  have hz := veil_pos (s) k l j
  have hf : ∑ i ∈ u, ‖coeff a t i‖ * weight (s) i ≤ 128*Stay.traceMass :=
    ((connector_trace a t).1.sum_le_tsum u
      (fun i _ => mul_nonneg (norm_nonneg _) (weight_pos ht i).le)).trans (connector_trace a t).2
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hz.le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => route_entry h hb a k l j i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hu : u.filter (· ∈ poles k l j) ⊆ poles k l j := fun i hi => (Finset.mem_filter.mp hi).2
  have hp : ((u.filter (· ∈ poles k l j)).card:ℝ) ≤ 4 := by
    exact_mod_cast (Finset.card_le_card hu).trans (poles_card k l j)
  exact (add_le_add (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ D*g^3*H*s))
    (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 8*s*(8*D^2*g^3*H)))).trans_eq
      (by unfold routeCost; ring)

theorem route_trace (h : Cubic.Pieces μ (anySlot (slots (s) V)) (s) D g H 1)
    (hb : Balanced μ V) (k l j : I) {f : ℝ → ℂ}
    (ht : Trace a t f (routeSum μ V k l j)) :
    veil (s) k l j * ‖deriv f t‖ ≤ 3 * routeCost D g H * s := by
  have hz := veil_pos (s) k l j
  refine le_of_tendsto (ht.series.norm.const_mul _) (.of_forall ?_)
  intro u
  simp only [routeSum,mul_add,Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hz.le).trans ?_
  rw [mul_add,mul_add]
  have he (p q r) (ha : veil (s) k l j = veil (s) p q r) :
      veil (s) k l j * ‖∑ i ∈ u, coeff a t i * route μ V p q r i‖ ≤ routeCost D g H * s :=
    ha ▸ route_finset h hb a p q r u
  exact (add_le_add (add_le_add (he k j l (by unfold veil;ring))
    (he j l k (by unfold veil;ring))) (he l k j (by unfold veil;ring))).trans_eq (by ring)

end Critical.Tangent.Cubic.Feed
