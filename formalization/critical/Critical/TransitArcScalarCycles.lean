import Critical.TransitArcScalarClosed
import Critical.TransitArcLoopSpeed
import Critical.TransitArcScalarFixedVersion

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)


variable (V : Channels Ω) (k l j i : I)


def cycles :=
  split μ V k j l i + split μ V j l k i + split μ V l k j i

variable {μ V} {t : ℝ} {a : RealAxis.HeatSymbol}
variable {Y : ℝ → Channels Ω} [IsFiniteMeasure μ]

theorem triangle_trace {A : Ω → ℝ} (h : Equation μ a t A Y) :
    Trace a t (fun s => triangle μ (Y s) k l j) (fun i => (cycles μ (Y t) k l j i).1) := by
  have he : Integrable (1 : Ω → ℝ) μ := integrable_const _
  have hf : Integrable ((1 : Ω → ℝ) * 1) μ := by rw [one_mul];exact he
  refine ((h.rows l k).value.triple_trace (h.rows k j).value (h.rows j l).value
    he he he hf hf hf (by rw [one_mul];exact hf)).congr ?_
  intro i
  rw [triple_swap,triple_tail,
    triple_tail μ (Y t l k).value ((Y t k i).chain (Y t i j)).value,
    triple_swap μ (Y t l k).value (Y t j l).value]
  rfl

theorem cycles_actual {U M : Ω → UnitTorusOperator} {v : Trajectory.Body}
    {E : Set Ω} (h : Active a t U) (he : MeasurableSet E) (hi : Integrable M (μ.restrict E)) :
    let W := readings a U v E M
    Trace a t (fun z => triangle μ (W z) k l j) (fun i => (cycles μ (W t) k l j i).1) ∧
    Trace a t (fun z => variation μ (W z) k l j) (fun i => (cycles μ (W t) k l j i).2) := by
  intro W
  refine ⟨?_,variation_actual h he hi k l j⟩
  obtain ⟨_,L,hl,_,hv⟩ := h.fixed_version v he hi
  have hf : (fun z => triangle μ (W z) k l j) = (fun z => triangle μ (L z) k l j) := by
    funext z
    unfold triangle W
    rw [hv,hv,hv]
  rw [hf]
  refine (triangle_trace k l j hl).congr ?_
  intro i
  simp only [cycles,split,inputColumn,Prod.fst_add,W,hv]

end Critical.Tangent.Cubic.Feed.Scalar
