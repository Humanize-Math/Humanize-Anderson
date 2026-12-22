import Critical.TransitArcLegOuterGate

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcLegOuterPassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegOuterPassSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}


variable {hr : 0 < r}


def EntryPrice (μ : Measure Ω) (hr : 0 < r) (Q : Ω → Op) (x y : UnitTorus) (A : ℝ) :=
  Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (Q v) (x,y)) A

omit [IsProbabilityMeasure μ] in
theorem EntryPrice.add {D : ℝ} (h : EntryPrice μ hr Q x y A) (g : EntryPrice μ hr U x y D)
    {V : Ω → Op} (he : ∀ v, V v = Q v + U v) :
    EntryPrice μ hr V x y (A+D) := by
  unfold EntryPrice
  simp_rw [he,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,inner_add_right]
  exact Bound.add h g (by decide)

omit [IsProbabilityMeasure μ] in
theorem leg_price_self
    (hu : ∀ z, ∃ d : ℝ, EntryPrice μ hr Q z y d ∧ edge γ w x z*d ≤ A) :
    EntryPrice μ hr Q x y A := by
  obtain ⟨d,h,h'⟩ := hu x
  exact Bound.mono h (by simpa [edge] using h')

theorem OuterGate.pass_left (h : OuterGate hr U w B γ) (hq : StronglyMeasurable Q)
    (hu : ∀ z, ∃ d : ℝ, EntryPrice μ hr Q z y d ∧ edge γ w x z*d ≤ A)
    (hw : 0 < w) (hc : edgeBound γ C) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    EntryPrice μ hr (fun v => (1 + U v * padded hr 1) * Q v) x y ((1+C*B)*A) := by
  have he : EntryPrice μ hr (fun v => U v * padded hr 1 * Q v) x y (C*B*A) :=
    h.left hq hu hw hc ha hb
  rw [add_mul,one_mul]
  exact (leg_price_self hu).add he (fun v => by rw [add_mul,one_mul])

theorem OuterGate.pass_right (h : OuterGate hr U w B γ) (hq : StronglyMeasurable Q)
    (hu : ∀ z, ∃ d : ℝ, EntryPrice μ hr Q x z d ∧ edge γ w y z*d ≤ A)
    (hw : 0 < w) (hc : edgeBound γ C) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    EntryPrice μ hr (fun v => Q v * (1 + padded hr 1 * U v)) x y ((1+C*B)*A) := by
  have he : EntryPrice μ hr (fun v => Q v * padded hr 1 * U v) x y (C*B*A) :=
    h.right hq hu hw hc ha hb
  obtain ⟨d,hd,hd'⟩ := hu y
  have h₀ : EntryPrice μ hr Q x y A := Bound.mono hd (by simpa [edge] using hd')
  rw [add_mul,one_mul]
  exact h₀.add he (fun v => by rw [mul_add,mul_one,mul_assoc])

end Critical.LinearFlow.Meter
