import Critical.TransitArcLegRate

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegTableSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

variable {C : ℝ}

structure ColumnRows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : Seed.Cover (Real.sqrt t)) (a₀ : HeatSymbol) (d : Modes.Sample (ℕ → Ω))
    (a L : Coordinates.Kinetic) (η K D κ : ℝ) : Prop where
  plain : VectorRows W p (columnOp a₀ d t a) (K*(t*η⁻¹)) D κ
  energy : VectorRows W p (fun z => stripJet a₀ t a L*columnOp a₀ d t a z)
    (K*(‖L‖*η⁻¹)) D κ

structure MotionRows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : Seed.Cover (Real.sqrt t)) (a₀ : HeatSymbol) (a L : Coordinates.Kinetic)
    (Q : (ℕ → Ω) → Op) (σ K D κ : ℝ) : Prop where
  marked : VectorRows W p (fun z => stripHeat a₀ t*Q z*stripHeat a₀ t)
    (K*(t^2*σ)) D κ
  mixed : VectorRows W p (mixedOp a₀ t a L Q) (K*(‖L‖*σ)) D κ

theorem ColumnRows.fields (h : ColumnRows W p a₀ d a L η K D κ)
    (ht : 0 < t) (hu : t ≤ 1) (hk : 0 < κ) (hd : 0 < D) (hc : 0 ≤ K) (hn : 0 < η) :
    NoiseLeg W p (smoothColumn a₀ d t a) (t*rowFactor κ K*η⁻¹) D (κ/8) ∧
    NoiseLeg W p (smoothEnergy a₀ d t a L) (rowFactor κ K*‖L‖*η⁻¹) D (κ/8) := by
  refine ⟨h.plain.price (K:=K) (C:=t*η⁻¹) ht hu hk (by positivity) hd
    (columnOp_apply ht) (by positivity) rfl (by ring),
    h.energy.price (K:=K) (C:=‖L‖*η⁻¹) ht hu hk (by positivity) hd ?_
      (by positivity) rfl (by ring)⟩
  intro z
  rw [smoothEnergy,columnOp_apply ht,ContinuousLinearMap.mul_apply]

theorem MotionRows.fields (h : MotionRows W p a₀ a L Q σ K D κ)
    (ht : 0 < t) (hu : t ≤ 1) (hk : 0 < κ) (hd : 0 < D) (hc : 0 ≤ K) (hs : 0 ≤ σ) :
    NoiseLeg W p (fun z => stripHeat a₀ t (Q z e₀)) (t^2*rowFactor κ K*σ) D (κ/8) ∧
    NoiseLeg W p (smoothCross a₀ t a L Q) (rowFactor κ K*‖L‖*σ) D (κ/8) := by
  refine ⟨h.marked.price (K:=K) (C:=t^2*σ) ht hu hk (by positivity) hd ?_
      (by positivity) rfl (by ring),
    h.mixed.price (K:=K) (C:=‖L‖*σ) ht hu hk (by positivity) hd
      (mixedOp_apply ht) (by positivity) rfl (by ring)⟩
  intro z
  rw [ContinuousLinearMap.mul_apply,strip_zero a₀ ht,ContinuousLinearMap.mul_apply]

end Critical.LinearFlow.Meter
