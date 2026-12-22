import Critical.TangentFlowTriple


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

/-! Each two- or three-slot projected cumulant has one marked edge.
Only that edge needs an integrable envelope. Ordinary edges are bounded
deterministically, with the bound allowed to depend on the cutoff. -/

def Slot.chain (X Y : Slot Ω) : Slot Ω :=
  ⟨X.value * Y.value, X.tangent*Y.value + X.value*Y.tangent⟩

structure Jet (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (A : Ω → ℝ)
    (X : ℝ → Slot Ω) (F : I → Slot Ω) : Prop where
  mark : Integrable A μ
  value : Curve a t 1 (fun s => (X s).value) (fun l => (F l).value)
  tangent : Curve a t A (fun s => (X s).tangent) (fun l => (F l).tangent)

namespace Jet
variable [IsFiniteMeasure μ] {A : Ω → ℝ} {X Y Z : ℝ → Slot Ω} {F G J : I → Slot Ω}
variable (h : Jet μ a t A X F) (p : Jet μ a t A Y G) (q : Jet μ a t A Z J)

include h p in
theorem double :
    Trace a t (fun s => d2 μ (X s) (Y s))
      (fun l => d2 μ (F l) (Y t) + d2 μ (X t) (G l)) := by
  have hi : Integrable (1 : Ω → ℝ) μ := integrable_const _
  refine ((h.tangent.pair_trace p.value h.mark hi (by simpa using h.mark)).add
    (h.value.pair_trace p.tangent hi p.mark (by simpa using h.mark))).congr ?_
  intro l
  unfold d2
  ring

include h p q in
theorem three :
    Trace a t (fun s => d3 μ (X s) (Y s) (Z s))
      (fun l => d3 μ (F l) (Y t) (Z t) + d3 μ (X t) (G l) (Z t) +
        d3 μ (X t) (Y t) (J l)) := by
  have hi : Integrable (1 : Ω → ℝ) μ := integrable_const _
  have hx := h.tangent.triple_trace p.value q.value h.mark hi hi
    (by simpa using h.mark) (by simpa using h.mark) (by simpa using hi) (by simpa using h.mark)
  have hy := h.value.triple_trace p.tangent q.value hi p.mark hi
    (by simpa using h.mark) (by simpa using hi) (by simpa using h.mark) (by simpa using h.mark)
  have hz := h.value.triple_trace p.value q.tangent hi hi q.mark
    (by simpa using hi) (by simpa using h.mark) (by simpa using h.mark) (by simpa using h.mark)
  refine ((hx.add hy).add hz).congr ?_
  intro l
  unfold d3
  ring

end Jet


end Critical.Tangent.Cubic
