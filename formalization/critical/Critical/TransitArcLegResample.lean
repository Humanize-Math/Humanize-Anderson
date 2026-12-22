import Critical.TransitArcLegCopy

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegResampleSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}


local notation "μ₂" => (Measure.prod μ₀ μ₀)

theorem local_block {Ξ Γ : Type} [MeasurableSpace Ξ] [MeasurableSpace Γ]
    {U : Ξ × Γ → Op} (μ : Measure Γ) [IsFiniteMeasure μ]
    (hu : StronglyMeasurable U) (b : Seed.Cover w) (i j : Fin b.n) (hr : 0 < r) :
    Measurable (fun z => blockSample b i j hr (∫ u, U (z,u) ∂μ)) :=
  block_measurable hu.integral_prod_right' b i j hr

structure ResampledKernel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (b : Seed.Cover w) (hr : 0 < r) (Q : (ℕ → Ω) → Op) (A D κ : ℝ) : Prop where
  measured : StronglyMeasurable Q
  price : ∀ i j, KernelMoments ν₀ hr Q (b.center i) (b.center j) w 4
    (rowPrice b i j κ A/blockScale w)
  near : ∀ i j, ∀ R : ℝ, D*w ≤ R → dist (b.center i) (b.center j) ≤ R/8 →
    ∃ U : (ℕ → Ω) × (ℕ → Ω) → Op, StronglyMeasurable U ∧ Integrable U μ₂ ∧
      StronglyMeasurable[(rawInfo W (Metric.closedBall (b.center i) (R/4))).space.prod
        inferInstance] U ∧ SameKernel ν₀ hr Q U ∧
      KernelMoments (twoCopies ν₀) hr (fun v => Q v.1 - U v) (b.center i) (b.center j) w 4
        (A*localTail κ w R/blockScale w)

theorem ResampledKernel.rows (h : ResampledKernel W b hr Q A D κ) :
    KernelRowData W b hr Q A D κ := by
  refine ⟨fun i j => block_measurable h.measured b i j hr,h.price,?_⟩
  intro i j R hR hd
  obtain ⟨U,hm,hi,hl,he,hf⟩ := h.near i j R hR hd
  exact ⟨replaceMean ν₀ U,@local_block w r _ _ (rawInfo W (Metric.closedBall (b.center i) (R/4))).space _ U μ₀ _ hl b i j hr,
    ((h.price i j).copy hm he).average hm hi,hf.average_diff h.measured hm hi⟩

end Critical.LinearFlow.Meter
