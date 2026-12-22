import Critical.TransitArcLegConditional

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegTwinSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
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

open Shield.Method
open scoped ScoreNoise
variable {S : Set UnitTorus}
local notation "vol₀" => (volume : Measure UnitTorus)

variable {T : localNoise univ → Op}



open Tangent.Even.Pieces

variable [StandardBorelSpace Ω] {x y : UnitTorus}


structure TwinTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (b : Seed.Cover w) (hr : 0 < r) (Q : (ℕ → Ω) → Op) (A D κ : ℝ) : Prop where
  size : ∀ i j, PointFourth μ₀ hr Q (b.center i) (b.center j) w
    (rowPrice b i j κ A/blockScale w)
  near : ∀ i j, ∀ R : ℝ, D*w ≤ R → dist (b.center i) (b.center j) ≤ R/8 →
    PointFourth (Twin.law μ₀ (rawInfo W (Metric.closedBall (b.center i) (R/4))).le)
      hr (fun v => Q v.1 - Q v.2) (b.center i) (b.center j) w (A*localTail κ w R/blockScale w)

theorem TwinTests.rows (h : TwinTests W b hr Q A D κ) (q : KernelReader W Q) :
    KernelRowData W b hr Q A D κ := by
  refine ⟨fun i j => block_measurable q.strong b i j hr,
    fun i j => (h.size i j).box q.strong,?_⟩
  intro i j R hR hd
  let S := Metric.closedBall (b.center i) (R/4)
  have hm : StronglyMeasurable[(rawInfo W S).space] (localMean W S Q) :=
    stronglyMeasurable_condExp
  have hm' := hm.mono (rawInfo W S).le
  refine ⟨localMean W S Q,?_,((h.size i j).localMean_bound q.integrable W S).box hm',
    ((h.near i j R hR hd).local_difference q.integrable).box (q.strong.sub hm')⟩
  have he : Continuous (fun M : Op => blockSample b i j hr M) := by
    unfold blockSample padded
    exact (slice_continuous b i).comp
      (((continuous_const.mul continuous_id).mul continuous_const).clm_apply continuous_const)
  exact (he.comp_stronglyMeasurable hm).measurable

end Critical.LinearFlow.Meter
