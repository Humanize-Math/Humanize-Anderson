import Critical.TransitArcSourceLow

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open LinearFlow.Meter
variable {J : Coordinates.Kinetic} {Q G : ℝ}

/-- Only the mean at zero and the increments of the low modes are
used. The kinetic symbol is put back in the differentiated increments. -/
structure Means (μ : Measure Ω) (t : ℝ) (V : Channels Ω) (J : Coordinates.Kinetic)
    (Q G : ℝ) : Prop where
  mass : radiusTime t*‖Z μ V 0‖ ≤ Q
  ordinary : ∀ k, Low k → ‖Z μ V k - Z μ V 0‖ ≤ Q
  scalar : radiusTime t*‖B μ V 0‖ ≤ G
  tangent : ∀ k, Low k → ‖B μ V k + (metricSymbol J k : ℂ) - B μ V 0‖ ≤ G

theorem Means.price (h : Means μ t V J Q G) (ht : radiusTime t ≤ 1) {k : I} (hk : Low k)
    (a : RealAxis.HeatSymbol) :
    ‖P μ a t V k‖ ≤ 1210*Q ∧ ‖P μ a t V k - P μ a t V 0‖ ≤ radiusTime t*(1210*Q) := by
  have hs : 0 ≤ radiusTime t := (pos _).le
  have hq : 0 ≤ Q := (mul_nonneg hs (norm_nonneg _)).trans h.mass
  constructor
  · have hh : radiusTime t*‖Z μ V k‖ ≤ 2*Q := by
      have hu := norm_add_le (Z μ V k - Z μ V 0) (Z μ V 0)
      rw [sub_add_cancel] at hu
      have hh := mul_le_mul_of_nonneg_left hu hs
      rw [mul_add] at hh
      linarith only [hh,h.mass,mul_le_mul_of_nonneg_left (h.ordinary k hk) hs,
        mul_le_of_le_one_left hq ht]
    rw [P,norm_mul]
    refine (mul_le_mul_of_nonneg_right (coeff_bound a t k) (norm_nonneg _)).trans ?_
    linarith only [hh,hq]
  rw [P,P,show coeff a t k * Z μ V k - coeff a t 0 * Z μ V 0 =
      coeff a t k * (Z μ V k - Z μ V 0) + (coeff a t k - coeff a t 0)*Z μ V 0 by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul (coeff_bound a t k) (h.ordinary k hk) (norm_nonneg _)
      (mul_nonneg zero_le_two hs)) (mul_le_mul_of_nonneg_right (hk.coeff_move a t)
      (norm_nonneg _))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h.mass hs,mul_nonneg hs hq]

def edgePrice (s Q G L : ℝ) :=
  4*(1210*Q)*G + 2*s*(1210*Q)*(512*L) + (1210*Q)*(1210*Q)*(512*L)

theorem Means.edge_bound (h : Means μ t V J Q G) (ht : radiusTime t ≤ 1)
    {k : I} (hk : Low k) (a : RealAxis.HeatSymbol) :
    ‖edge μ a t V (metricSymbol J k) k‖ ≤ edgePrice (radiusTime t) Q G ‖J‖ := by
  refine remain_bound (pos t).le (h.price ht hk a).1 (h.price ht Low.zero a).1
    (mark_bound ?_) (h.price ht hk a).2 h.scalar (h.tangent k hk) (hk.symbol J)
  linarith only [h.mass,mul_nonneg (pos t).le (norm_nonneg (Z μ V 0))]

end Critical.Tangent.Cubic.Feed
