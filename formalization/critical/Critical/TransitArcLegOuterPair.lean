import Critical.TransitArcLegOuterPass

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcLegOuterPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegOuterPairSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}


variable {hr : 0 < r}



def Across (μ : Measure Ω) (hr : 0 < r) (Q : Ω → Op) (x y : UnitTorus) (w γ A : ℝ) : Prop :=
  ∀ z l, ∃ d : ℝ, EntryPrice μ hr Q z l d ∧ edge γ w x z*(edge γ w y l*d) ≤ A

theorem OuterGate.pair (h : OuterGate hr U w B γ) (g : OuterGate hr V w B γ)
    (hq : StronglyMeasurable Q) (hu : Across μ hr Q x y w γ A)
    (hw : 0 < w) (hc : edgeBound γ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hC : 0 ≤ C) :
    EntryPrice μ hr (fun v => (1 + U v * padded hr 1) * Q v * (1 + padded hr 1 * V v))
      x y ((1+C*B)^2*A) := by
  let R := fun v => (1 + U v * padded hr 1) * Q v
  have hm : StronglyMeasurable R :=
    (stronglyMeasurable_const.add (h.read.mul stronglyMeasurable_const)).mul hq
  rw [sq,mul_assoc]
  refine g.pass_right hm ?_ hw hc (by positivity) hb
  intro l
  have hp : 0 < edge γ w y l := Real.exp_pos _
  refine ⟨_,h.pass_left hq (A:=A / edge γ w y l) ?_ hw hc (by positivity) hb,?_⟩
  · intro z
    obtain ⟨d,hd,he⟩ := hu z l
    refine ⟨d,hd,(le_div_iff₀ hp).mpr ?_⟩
    exact le_trans (le_of_eq (by ring)) he
  exact le_of_eq (by field_simp)

end Critical.LinearFlow.Meter
