import Critical.TangentFlowJump


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance spacePairRuleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open scoped ENNReal
variable {X Y Z R : Slot Ω}


/-- Multiplication of observable values transports their directional
    derivative by the product rule. -/
def twin (X Y : Slot Ω) : Slot Ω :=
  ⟨X.value * Y.value,X.tangent * Y.value + X.value * Y.tangent⟩

namespace Admissible

theorem twin_ok (a : Admissible μ X) (b : Admissible μ Y) :
    Admissible μ (twin X Y) :=
  ⟨b.bounded.mul a.bounded,(a.finite.mul_of_top_left b.bounded).add
    (b.finite.mul_of_top_right a.bounded)⟩

theorem full_pair (a : Admissible μ X) (b : Admissible μ Y) :
    d2 μ X Y = avg μ (twin X Y).tangent -
      avg μ X.tangent * avg μ Y.value - avg μ X.value * avg μ Y.tangent := by
  simp only [d2,pair,twin,avg_add (a.finite.mul_of_top_left b.bounded)
    (b.finite.mul_of_top_right a.bounded)]
  ring

theorem full_triple (a : Admissible μ X) (b : Admissible μ Y) (c : Admissible μ Z) :
    d2 μ X (twin Y Z) = d3 μ X Y Z +
      d2 μ X Y*avg μ Z.value + pair μ X.value Y.value*avg μ Z.tangent +
      d2 μ X Z*avg μ Y.value + pair μ X.value Z.value*avg μ Y.tangent := by
  rw [← product2]
  have h₁ := b.finite.mul_of_top_left c.bounded
  have h₂ := c.finite.mul_of_top_right b.bounded
  simp only [d2,twin,source2,pair,mul_add,avg_add h₁ h₂,
    avg_add (h₁.mul_of_top_right a.bounded) (h₂.mul_of_top_right a.bounded)]
  ring

theorem full_fourth (a : Admissible μ X) (b : Admissible μ Y) (c : Admissible μ Z)
    (d : Admissible μ R) :
    d3 μ X Y (twin Z R) = d4 μ X Y Z R +
      d3 μ X Y Z*avg μ R.value + triple μ X.value Y.value Z.value*avg μ R.tangent +
      d3 μ X Y R*avg μ Z.value + triple μ X.value Y.value R.value*avg μ Z.tangent +
      d2 μ X Z*pair μ Y.value R.value + pair μ X.value Z.value*d2 μ Y R +
      d2 μ X R*pair μ Y.value Z.value + pair μ X.value R.value*d2 μ Y Z := by
  rw [← product3]
  have h₁ := c.finite.mul_of_top_left d.bounded
  have h₂ := d.finite.mul_of_top_right c.bounded
  have ht := (a.twin_ok b).bounded
  change MemLp (X.value * Y.value) ∞ μ at ht
  simp only [d3,twin,source3,triple,mul_add,avg_add h₁ h₂,
    avg_add (h₁.mul_of_top_right a.bounded) (h₂.mul_of_top_right a.bounded),
    avg_add (h₁.mul_of_top_right b.bounded) (h₂.mul_of_top_right b.bounded),
    avg_add (h₁.mul_of_top_right ht) (h₂.mul_of_top_right ht)]
  ring

end Admissible
end Critical.Tangent.Cubic
