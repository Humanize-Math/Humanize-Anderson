import Critical.TransitArcLegRows
import Critical.TransitArcLegFields
import Critical.TransitArcShapeDisplacement

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegActionSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

def blockVector (b : Seed.Cover w) (M : (ℕ → Ω) → Op)
    (i j : Fin b.n) (z : ℕ → Ω) := slice b i (M z (slice b j e₀))

def VectorRows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (b : Seed.Cover w) (M : (ℕ → Ω) → Op) (A D κ : ℝ) : Prop :=
  ∀ i j, LocalVector W b i j (blockVector b M i j) A D κ

theorem VectorRows.noise (h : VectorRows W b Q A D κ) (hw : 0 < w) (hu : w ≤ 1)
    (hk : 0 < κ) (ha : 0 ≤ A) (hd : 0 < D) (he : ∀ z, F z = Q z e₀) :
    NoiseLeg W b F (packing κ*(2*A)) D (κ/8) := by
  refine noise_of_rows hw hu hk ha hd (blockVector b Q) h ?_
  intro i z
  have h₀ : F z = ∑ j, Q z (slice b j e₀) := by
    rw [← map_sum,slice_sum,he]
  rw [h₀]
  unfold blockVector slice
  rw [restrictedTorusL2_sum]

def columnOp (a₀ : HeatSymbol) (d : Modes.Sample (ℕ → Ω)) (t : ℝ)
    (a : Coordinates.Kinetic) (z : ℕ → Ω) :=
  stripHeat a₀ t*shapeOp (refSum t a 0) (reaction d t a z)*stripHeat a₀ t

def mixedOp (a₀ : HeatSymbol) (t : ℝ) (a L : Coordinates.Kinetic)
    (Q : (ℕ → Ω) → Op) (z : ℕ → Ω) :=
  stripJet a₀ t a L*stripHeat a₀ t*((refSum t a 0:ℂ) • Q z)*stripHeat a₀ t

theorem columnOp_apply (ht : 0 < t) (z : ℕ → Ω) :
    smoothColumn a₀ d t a z = columnOp a₀ d t a z e₀ := by
  rw [columnOp,ContinuousLinearMap.mul_apply,strip_zero a₀ ht,ContinuousLinearMap.mul_apply]
  rfl

omit [MeasurableSpace Ω] in
theorem mixedOp_apply (ht : 0 < t) (z : ℕ → Ω) :
    smoothCross a₀ t a L Q z = mixedOp a₀ t a L Q z e₀ := by
  rw [mixedOp,ContinuousLinearMap.mul_apply,strip_zero a₀ ht,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply]
  rfl

end Critical.LinearFlow.Meter
