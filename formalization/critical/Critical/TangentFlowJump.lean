import Critical.TangentFlowSourceMean


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open scoped ENNReal
variable {X Y Z R : Slot Ω}

def gapSlot (X Y : Slot Ω) : Slot Ω := ⟨X.value-Y.value,X.tangent-Y.tangent⟩

structure Admissible (μ : Measure Ω) (X : Slot Ω) : Prop where
  bounded : MemLp X.value ∞ μ
  finite : Integrable X.tangent μ

variable [IsFiniteMeasure μ]

theorem Active.admissible {U M : Ω → UnitTorusOperator} {v : Trajectory.Body}
    {E : Set Ω} (h : Active a t U) (he : MeasurableSet E) (hi : Integrable M (μ.restrict E))
    (i j : I) : Admissible μ (readings a U v E M t i j) := by
  obtain ⟨_,_,hY,hy⟩ := h.representative v he hi
  have hh := hY.rows i j
  have hc := hh.value.value
  obtain ⟨B,_,hb⟩ := hc.bound
  refine ⟨MemLp.ae_eq (hy t i j).left.symm ?_,
    (hh.tangent.value.integrable hh.mark).congr (hy t i j).right.symm⟩
  exact memLp_top_of_bound hc.measured.aestronglyMeasurable B (.of_forall fun z => by
    simpa using hb z)

omit [IsFiniteMeasure μ] in
private theorem subtract {U V : Random Ω} (hu : Integrable U μ) (hv : Integrable V μ) :
    avg μ (U-V) = avg μ U - avg μ V := integral_sub hu hv

theorem Admissible.pair_sub (a : Admissible μ X) (b : Admissible μ Y) (c : Admissible μ Z) :
    d2 μ (gapSlot X Y) Z = d2 μ X Z - d2 μ Y Z := by
  simp only [d2,pair,gapSlot,sub_mul,subtract a.finite b.finite,
    subtract (a.bounded.integrable (by simp)) (b.bounded.integrable (by simp)),
    subtract (a.finite.mul_of_top_left c.bounded) (b.finite.mul_of_top_left c.bounded),
    subtract (c.finite.mul_of_top_right a.bounded) (c.finite.mul_of_top_right b.bounded)]
  ring

omit [IsFiniteMeasure μ] in
private theorem expand {U V L W : Random Ω}
    (hu : Integrable U μ) (hv : Integrable V μ)
    (hu₁ : Integrable (U*L) μ) (hv₁ : Integrable (V*L) μ)
    (hu₂ : Integrable (U*W) μ) (hv₂ : Integrable (V*W) μ)
    (hu₃ : Integrable (U*L*W) μ) (hv₃ : Integrable (V*L*W) μ) :
    triple μ (U-V) L W = triple μ U L W - triple μ V L W := by
  simp only [triple,sub_mul,subtract hu hv,subtract hu₁ hv₁,subtract hu₂ hv₂,subtract hu₃ hv₃]
  ring

theorem Admissible.triple_sub (a : Admissible μ X) (b : Admissible μ Y) (c : Admissible μ Z)
    (d : Admissible μ R) :
    d3 μ (gapSlot X Y) Z R = d3 μ X Z R - d3 μ Y Z R := by
  have hx := a.bounded.integrable (by simp)
  have hy := b.bounded.integrable (by simp)
  simp only [d3,gapSlot,expand a.finite b.finite
    (a.finite.mul_of_top_left c.bounded) (b.finite.mul_of_top_left c.bounded)
    (a.finite.mul_of_top_left d.bounded) (b.finite.mul_of_top_left d.bounded)
    ((a.finite.mul_of_top_left c.bounded).mul_of_top_left d.bounded)
    ((b.finite.mul_of_top_left c.bounded).mul_of_top_left d.bounded),
    expand hx hy (c.finite.mul_of_top_right a.bounded) (c.finite.mul_of_top_right b.bounded)
      (hx.mul_of_top_left d.bounded) (hy.mul_of_top_left d.bounded)
      ((c.finite.mul_of_top_right a.bounded).mul_of_top_left d.bounded)
      ((c.finite.mul_of_top_right b.bounded).mul_of_top_left d.bounded),
    expand hx hy (hx.mul_of_top_left c.bounded) (hy.mul_of_top_left c.bounded)
      (d.finite.mul_of_top_right a.bounded) (d.finite.mul_of_top_right b.bounded)
      (d.finite.mul_of_top_right (c.bounded.mul a.bounded))
      (d.finite.mul_of_top_right (c.bounded.mul b.bounded))]
  ring

end Critical.Tangent.Cubic
