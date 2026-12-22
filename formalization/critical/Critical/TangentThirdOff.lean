import Critical.TangentThirdPaymentRule


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextOffFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {μ} {V : Channels Ω}

theorem resonance_le (k : I) : ((resonance k).card : ℝ) ≤ 3 := by
  have hh : (resonance k).card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])) 1)
  exact_mod_cast hh

/-- Only three resonances can remain from all 24 products of lower
orders. Their price is charged separately from the four-point cumulant. -/
theorem Balanced.transport_price (h : Balanced μ V) {B : ℝ} (hb : 0 ≤ B)
    (hc : 0 ≤ C)
    (hf : ∀ k l, ‖fourthRoute μ V k l‖ ≤ C*weight (radiusTime t) k * weight (radiusTime t) l)
    (hs : ∀ k, ∀ l ∈ resonance k, ‖splitRoute μ V k l‖*(radiusTime t)^2 ≤
      B*weight (radiusTime t) k * weight (radiusTime t) l)
    (a : RealAxis.HeatSymbol) :
    Price (radiusTime t) (128*Stay.traceMass*C + 24*B) (transport μ a t V) := by
  have ht := pos t
  have hp := Stay.traceMass_nonneg
  refine ⟨ht,by positivity,fun k => ?_⟩
  have hk := weight_pos ht k
  have hr : Price (radiusTime t) (C*weight (radiusTime t) k) (fourthRoute μ V k) :=
    ⟨ht,by positivity,hf k⟩
  have hx := connector_payment a (resonance k) hr (mul_nonneg hb hk.le)
    (fun _ hl => h.off hl) (hs k)
  simp only [splitRoute,add_sub_cancel] at hx
  refine hx.trans ?_
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (resonance_le k) (by positivity))) (le_of_eq (by ring))

/-- The diagonal of the full tensor need never be stored as an additional
state. Only its three connected four-point coefficients occur. -/
theorem fourth_route_bound (k l : I) (M : ℝ)
    (hx : ‖d4 μ (V 0 k) (V k 0) (V 0 l) (V l 0)‖ ≤ M)
    (hy : ‖d4 μ (V 0 0) (V k 0) (V 0 l) (V l k)‖ ≤ M)
    (hz : ‖d4 μ (V 0 0) (V 0 k) (V k l) (V l 0)‖ ≤ M) :
    ‖fourthRoute μ V k l‖ ≤ 3*M := by
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hx hy)) hz).trans_eq (by ring))

end Critical.Tangent.Cubic
