import Critical.TransitArcLegReader

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegChecksSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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


def PointFourth {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) (hr : 0 < r)
    (Q : Ξ → Op) (x y : UnitTorus) (w A : ℝ) : Prop :=
  ∀ p q : UnitTorus, dist p x ≤ w → dist q y ≤ w →
    Bound μ 4 (fun z => physicalHeatSmoothedKernel hr (Q z) (p,q)) A

theorem PointFourth.box {Ξ : Type} [MeasurableSpace Ξ] {ν : ProbabilityMeasure Ξ}
    {U : Ξ → Op} {x y : UnitTorus}
    (h : PointFourth (ν : Measure Ξ) hr U x y w A) (hu : StronglyMeasurable U) :
    KernelMoments ν hr U x y w 4 A := by
  refine ⟨kernel_joint hu hr,?_⟩
  have he (z : UnitTorus) : ∀ᵐ p ∂(vol₀).restrict (testing w z), dist p z ≤ w :=
    ae_restrict_mem (show MeasurableSet (testing w z) from measurableSet_closedBall)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (he x),
    Measure.quasiMeasurePreserving_snd.ae (he y)] with p hx hy
  exact h _ _ hx hy

structure ReaderTests (b : Seed.Cover w) (hr : 0 < r) (q : KernelReader W Q) (A D κ : ℝ) :
    Prop where
  size : ∀ i j, PointFourth μ₀ hr Q (b.center i) (b.center j) w
    (rowPrice b i j κ A/blockScale w)
  near : ∀ i j, ∀ R : ℝ, D*w ≤ R → dist (b.center i) (b.center j) ≤ R/8 →
    PointFourth μ₂ hr (q.error
      (show MeasurableSet (Metric.closedBall (b.center i) (R/4)) from measurableSet_closedBall))
      (b.center i) (b.center j) w (A*localTail κ w R/blockScale w)

theorem ReaderTests.rows {q : KernelReader W Q} (h : ReaderTests b hr q A D κ) :
    KernelRowData W b hr Q A D κ := by
  refine refresh_rows q.strong q.integrable q.read q.law (fun i j => (h.size i j).box q.strong) ?_
  intro i j R hR hd
  exact PointFourth.box (ν:=twoCopies ν₀) (h.near i j R hR hd) (q.error_strong _)

end Critical.LinearFlow.Meter
