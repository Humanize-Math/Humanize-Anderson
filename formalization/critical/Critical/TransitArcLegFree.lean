import Critical.TransitArcLegCentered

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegFreeSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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




open Trajectory.Body
local instance arcLegFreeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def greenColumn (t : ℝ) (a : Coordinates.Kinetic) (ha : ‖a‖ ≤ 1/8) :=
  green (Modes.matrixHeat _ (cube (0,0,a) ha)) t

theorem greenColumn_mode (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (k : Grid 4) :
    greenColumn t a ha (torusOperatorMode 1 k) =
      (((refSum t a k)⁻¹:ℝ):ℂ) • torusOperatorMode 1 k := by
  have he : (refSum t a k)⁻¹ = cutoffGreenSymbol t (refSymbol a k) :=
    (eq_inv_of_mul_eq_one_left (cutoffGreenSymbol_mul_regularized ht (refSymbol_pos ha k))).symm
  rw [greenColumn,green,HeatSymbol.shortGreen_mode,he]
  simp only [HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),Real.sq_sqrt ht.le]
  rfl

def centeredColumn (d : Modes.Sample (ℕ → Ω)) (t : ℝ) (a : Coordinates.Kinetic)
    (ha : ‖a‖ ≤ 1/8) (z : ℕ → Ω) : Op :=
  (refSum t a 0:ℂ) • (reaction d t a z-greenColumn t a ha)

theorem centeredColumn_constant (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (z : ℕ → Ω) :
    centeredColumn d t a ha z e₀ = rawColumn d t a z e₀ := by
  simp only [centeredColumn,smul_sub,ContinuousLinearMap.sub_apply,rawColumn,shapeOp,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,greenColumn_mode ht ha,
    smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (refSum_pos ht ha 0).ne',
    Complex.ofReal_one,one_smul]

theorem free_kernel (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hr : 0 < t/512)
    (h₁ : KernelRowData W p hr (centeredColumn d t a ha) (K*(t*η⁻¹)) D κ)
    (h₂ : KernelRowData W p hr (fun z => stripJet flatLeg t a L*centeredColumn d t a ha z)
      (K*(‖L‖*η⁻¹)) D κ) :
    CenteredKernel W p hr d a L η K D κ :=
  ⟨_,centeredColumn_constant ht ha,h₁,h₂⟩

end Critical.LinearFlow.Meter
