import Critical.TransitArcLoopTotal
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

theorem variation_actual [IsFiniteMeasure μ] {U M : Ω → UnitTorusOperator} {v : Trajectory.Body}
    {E : Set Ω} (h : Active a t U) (he : MeasurableSet E) (hi : Integrable M (μ.restrict E))
    (k l j : I) :
    let W := readings a U v E M
    Trace a t (fun z => variation μ (W z) k l j) (routeSum μ (W t) k l j) := by
  intro W
  obtain ⟨_,Y,hy,hv⟩ := h.representative v he hi
  have he₁ : (fun z => variation μ (W z) k l j) = (fun z => variation μ (Y z) k l j) :=
    funext fun z => (hv z l k).third (hv z k j) (hv z j l)
  have he₂ (k l j i) : route μ (W t) k l j i = route μ (Y t) k l j i :=
    (hv t k l).ternary (hv t l j) (hv t j i) (hv t i k)
  have he₃ : routeSum μ (W t) k l j = routeSum μ (Y t) k l j := by
    funext i
    simp only [routeSum,he₂]
  rw [he₁,he₃]
  exact variation_trace hy k l j

variable {N σ : ℝ}
local notation "R" => Origin.root N

theorem Wide.route_price (hn : Wide N) (hs : 0 ≤ σ) :
    3*routeCost (allowanceScale N) (1/Real.sqrt N) (duoScale N σ) ≤ σ/(R)^137 := by
  have hp := zero_lt_one.trans_le hn.1
  have hx : 0 < R := by linarith only [hn.2.1]
  have ha : 0 ≤ allowanceScale N := by unfold allowanceScale;positivity
  have hd : allowanceScale N ≤ R :=
    Real.rpow_le_rpow_of_exponent_le hn.1 (by norm_num)
  have ht : 128*Stay.traceMass ≤ R := by linarith only [hn.2.2,hn.2.1]
  have hr : 771 ≤ R := by linarith only [hn.2.1]
  have he : Real.sqrt N = (R)^50 := by
    rw [Real.sqrt_eq_rpow]
    unfold Origin.root
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  rw [routeCost,duoScale,he]
  refine le_trans (b:=3*((R)*((R)*(1/(R)^50)^3*((R)^10*σ)) +
    32*(8*(R)^2*(1/(R)^50)^3*((R)^10*σ)))) ?_ ?_
  · have hm := Stay.traceMass_nonneg
    gcongr
  refine le_trans (b:=771*(σ/(R)^138)) (le_of_eq ?_) ?_
  · field_simp
    ring
  exact (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ σ/(R)^138)).trans_eq
    (by field_simp; ring)

theorem Wide.variation_price (hn : Wide N) (hs : 0 ≤ σ) :
    allowanceScale N * (1/Real.sqrt N)^2 * duoScale N σ ≤ σ/(R)^89 := by
  have hx : 0 < R := by linarith only [hn.2.1]
  exact (mul_le_mul_of_nonneg_right hn.external.2
    (show 0 ≤ (R)^10*σ by positivity)).trans_eq (by field_simp; ring)

end Critical.Tangent.Cubic.Feed
