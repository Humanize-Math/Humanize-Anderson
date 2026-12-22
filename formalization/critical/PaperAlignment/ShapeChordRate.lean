import PaperAlignment.ShapeChordNative
import PaperAlignment.ShapeChordRows

/-! The operator rows read the pathwise derivative at a fixed
reference equal to the anchor's principal matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordRateOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent
open Gauge.Shot (sandwich sandwich_pairing lift)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

open Shield.Reset LinearFlow
local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
variable (h : (F.pinned r₀).Room w)
local notation "c₀" => h.contact p.bound p.arc

open TwoLoop.Physical LinearFlow.Meter
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
variable (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (σ : ℝ) (X : Bloc)
local notation "M₀" => nativeRef p h

theorem native_rate (k : Grid 4) (z : ℕ → Ω) :
    modeRate p h (M₀) (directionAt σ w.2.1.2.1 X) X.1 k z = p.factorAt h k * obs k (physicalMap p h σ z X) := by
  let D := h.velocity (directionAt σ w.2.1.2.1 X) z (h.shapeJet φ ψ (directionAt σ w.2.1.2.1 X) X.1 z) (k₀)
  have he : markedState p h (M₀) k z = lift (c₀) z (e k) := by
    apply Subtype.ext
    exact congrArg (fun T : Op => T (e k)) (native_inverse p h z)
  change _ = _ * (⟪e k,Gauge.Shot.sandwich (c₀) z (directionAt σ w.2.1.2.1 X).2.1 D (e k)⟫_ℂ).re
  rw [← inner_conj_symm,Complex.conj_re,sandwich_pairing,native_price,mul_assoc,
    mul_div_cancel₀ _ (sq_pos_of_pos (c₀).base_pos).ne',mul_neg,← neg_mul]
  dsimp only [modeRate,markedResponse]
  rw [he]
  rfl

theorem native_spectrum (k : Grid 4) :
    (∫ z in (E₀), modeRate p h (M₀) (directionAt σ w.2.1.2.1 X) X.1 k z ∂ν₀) = spectrum p h hw σ X k := by
  simp_rw [native_rate]
  rw [integral_const_mul]
  rfl

theorem native_variance :
    2 * (∫ z in (E₀), centered p h (M₀) z * modeRate p h (M₀) (directionAt σ w.2.1.2.1 X) X.1 0 z ∂ν₀) =
      varianceRow p h hw σ X := by
  rw [varianceRow_eq]
  simp only [centered,native_mode,native_rate,p.factorAt_zero,one_mul]
  rfl

end ShapeGauges
end Critical.Shield.Method.Vary
end