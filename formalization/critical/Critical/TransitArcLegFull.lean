import Critical.TransitArcLegSplit
import Critical.TransitArcLegCoordinate

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegFullSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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



open Shield.Method
open scoped ScoreNoise
variable {S : Set UnitTorus}
local notation "vol₀" => (volume : Measure UnitTorus)


variable {T : localNoise univ → Op}

def refreshed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (h : MeasurableSet S) (T : localNoise univ → Op)
    (v : (ℕ → Ω) × (ℕ → Ω)) :=
  T (joinedNoise h (splitSample W S v))

theorem refresh_self (h : MeasurableSet S) (ht : StronglyMeasurable T)
    (he : ∀ᵐ z ∂μ₀, T (rawRead W univ z) = Q z) :
    ∀ᵐ z ∂μ₀, refreshed W h T (z,z) = Q z := by
  have hh : ∀ᵐ z ∂μ₀, T (joinedNoise h (splitSample W S (z,z))) = T (rawRead W univ z) :=
    strong_of_coordinates (X:=fun z => joinedNoise h (splitSample W S (z,z)))
      (Y:=rawRead W univ) (joined_coordinate W h) ht
  filter_upwards [hh,he] with z h₁ h₂
  exact h₁.trans h₂

theorem refresh_rows (hm : StronglyMeasurable Q) (hi : Integrable Q μ₀)
    (ht : StronglyMeasurable T) (he : ∀ᵐ z ∂μ₀, T (rawRead W univ z) = Q z)
    (hp : ∀ i j, KernelMoments ν₀ hr Q (b.center i) (b.center j) w 4
      (rowPrice b i j κ A/blockScale w))
    (hl : ∀ i j, ∀ R : ℝ, D*w ≤ R → dist (b.center i) (b.center j) ≤ R/8 →
        KernelMoments (twoCopies ν₀) hr (fun v => Q v.1 - refreshed W
          (show MeasurableSet (Metric.closedBall (b.center i) (R/4)) from measurableSet_closedBall) T v)
          (b.center i) (b.center j) w 4 (A*localTail κ w R/blockScale w)) :
    KernelRowData W b hr Q A D κ := by
  refine raw_kernel_rows hm hi hp ?_
  intro i j R hR hd
  have hs : MeasurableSet (Metric.closedBall (b.center i) (R/4)) := measurableSet_closedBall
  exact ⟨T ∘ joinedNoise hs,ht.comp_measurable (joined_meas hs),refresh_self hs ht he,
    hl i j R hR hd⟩

end Critical.LinearFlow.Meter
