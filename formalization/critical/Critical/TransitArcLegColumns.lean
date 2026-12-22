import Critical.TransitArcLegPoint
import Critical.TransitArcLegFlat
import Critical.TransitArcLegWindow

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegColumnsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

def rawColumn (d : Modes.Sample (ℕ → Ω)) (t : ℝ) (a : Coordinates.Kinetic) (z : ℕ → Ω) :=
  shapeOp (refSum t a 0) (reaction d t a z)

theorem padded_product (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hr : 0 < t/512)
    (L : Coordinates.Kinetic) (M : Op) :
    stripJet flatLeg t a L*(stripHeat flatLeg t*M*stripHeat flatLeg t) =
      padded hr (stripJet flatLeg t a L*M) := by
  rw [← flat_padded ht hr,← mul_assoc,← mul_assoc,flat_commute ht ha L,
    mul_assoc (stripHeat flatLeg t) (stripJet flatLeg t a L) M]

theorem column_rows (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hr : 0 < t/512)
    (hk : 0 ≤ K) (hn : 0 < η)
    (h₁ : KernelRowData W p hr (rawColumn d t a) (K*(t*η⁻¹)) D κ)
    (h₂ : KernelRowData W p hr (fun z => stripJet flatLeg t a L*rawColumn d t a z)
      (K*(‖L‖*η⁻¹)) D κ) :
    ColumnRows W p flatLeg d a L η K D κ := by
  have hw := Real.sqrt_pos.mpr ht
  constructor
  · have he : columnOp flatLeg d t a = fun z => padded hr (rawColumn d t a z) :=
      funext fun _ => flat_padded ht hr _
    rw [he]
    exact h₁.rows hw (by positivity)
  have he : (fun z => stripJet flatLeg t a L*columnOp flatLeg d t a z) =
      fun z => padded hr (stripJet flatLeg t a L*rawColumn d t a z) :=
    funext fun _ => padded_product ht ha hr _ _
  rw [he]
  exact h₂.rows hw (by positivity)

theorem motion_rows (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hr : 0 < t/512)
    (hk : 0 ≤ K) (hs : 0 ≤ σ)
    (h₁ : KernelRowData W p hr Q (K*(t^2*σ)) D κ)
    (h₂ : KernelRowData W p hr (fun z => stripJet flatLeg t a L*((refSum t a 0:ℂ) • Q z))
      (K*(‖L‖*σ)) D κ) :
    MotionRows W p flatLeg a L Q σ K D κ := by
  have hw := Real.sqrt_pos.mpr ht
  constructor
  · simp_rw [flat_padded ht hr]
    exact h₁.rows hw (by positivity)
  have he : mixedOp flatLeg t a L Q =
      fun z => padded hr (stripJet flatLeg t a L*((refSum t a 0:ℂ) • Q z)) := by
    funext z
    rw [mixedOp,mul_assoc (stripJet flatLeg t a L),
      mul_assoc (stripJet flatLeg t a L),padded_product ht ha hr]
  rw [he]
  exact h₂.rows hw (by positivity)

end Critical.LinearFlow.Meter
