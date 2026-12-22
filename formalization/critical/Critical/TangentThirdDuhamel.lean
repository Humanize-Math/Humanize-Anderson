import Critical.TangentThirdRoute


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextDuhamelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {μ} {D g H R L : ℝ} {a : RealAxis.HeatSymbol} {W : ℝ → Channels Ω} {V : Channels Ω}
open Set

/-- T:cov and the cubic part of T:forth for an arbitrary finite itinerary.
All physical source orders above three are local to a single arc. The
only previous three-slot quantity on the right is the fixed price at r. -/
theorem Route.estimate {Y : Channels Ω} (h : Route μ D g H M r V t Y L)
    (hd : 0 ≤ D) (hg : 0 ≤ g) (hh : 0 ≤ H) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (p : Price (radiusTime r) C (third μ V))
    (hf : L*flowCost D ≤ R) (hv : L*varianceCost D L ≤ R) :
    Price (radiusTime t) (R*g^3*H) (third μ Y - third μ V) ∧
    |(variance μ V).re - (variance μ Y).re| ≤ R*
      (charge (radiusTime r) (third μ V) + g^3*H + g^2*M) := by
  obtain ⟨_,_,h₃,h₂⟩ := h.tally hd hg hh hm hl p le_rfl
  refine ⟨h₃.weaken (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf (pow_nonneg hg _)) hh),?_⟩
  rw [abs_sub_comm,← Complex.sub_re,add_assoc]
  have hx : 0 ≤ total μ r V g H M :=
    add_nonneg p.sharp.nonnegative (bill_pos hg hh hm)
  exact (Complex.abs_re_le_norm _).trans (h₂.trans (mul_le_mul_of_nonneg_right hv hx))

/-- The factor on the two estimates can be taken to be a fixed polynomial
in the moment constant and total length, independent of the number of cuts. -/
def billFactor (D L : ℝ) := L * (flowCost D + varianceCost D L)

theorem Route.duhamel {Y : Channels Ω} (h : Route μ D g H M r V t Y L)
    (hd : 0 ≤ D) (hg : 0 ≤ g) (hh : 0 ≤ H) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (p : Price (radiusTime r) C (third μ V)) (hz : billFactor D L ≤ R) :
    Price (radiusTime t) (R*g^3*H) (third μ Y - third μ V) ∧
    |(variance μ V).re - (variance μ Y).re| ≤ R*
      (charge (radiusTime r) (third μ V) + g^3*H + g^2*M) := by
  unfold billFactor at hz
  rw [mul_add] at hz
  exact h.estimate hd hg hh hm hl p
    ((le_add_of_nonneg_right (mul_nonneg hl (zero_le_one.trans (varianceCost_one hd hl)))).trans hz)
    ((le_add_of_nonneg_left (mul_nonneg hl (zero_le_one.trans (flowCost_one hd)))).trans hz)

end Critical.Tangent.Cubic
