import PaperAlignment.ShapeChordRows

/-! On the subspace that does not move the mollifier these rows
agree with the original physical tangent rows, at every contact. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordFlatOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000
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
open Gauge.Shot (sandwich)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open TwoLoop.Physical (obs)

variable (σ : ℝ) (X : Bloc) (hX : X.1 = 0)

include hX in
theorem flat_direction : directionAt σ w.2.1.2.1 X = forward σ w.2.1.2.1 X := by
  simp [directionAt,forward,hX]

include hX in
theorem flat_initial (z : ℕ → Ω) :
    h.shapeJet φ ψ (directionAt σ w.2.1.2.1 X) X.1 z = h.initialJet (directionAt σ w.2.1.2.1 X) (F.pinned r₀).surface z := by
  have he : retain (h.noise z) = h.noise z := by
    refine ContinuousMap.ext fun x => ?_
    rw [retain_apply,Room.noise]
    exact Complex.ext rfl (by rw [Complex.ofReal_im,UnitTorusMollifier.sample_real])
  simp only [Room.initialJet,Room.rawJet,Room.shapeJet,show (directionAt σ w.2.1.2.1 X).1 = 0 from rfl,he,
    hX,zero_smul,zero_mul,map_zero,smul_zero,add_zero,sub_zero]

include hX hw in
theorem flat_map :
    ∀ᵐ z ∂(ν₀).restrict (E₀), physicalMap p h σ z X = p.forwardMap h σ z X := by
  filter_upwards [h.tangentJet_eq hw (j:=k₀) p.bound (directionAt σ w.2.1.2.1 X)] with z hz
  change Gauge.Shot.sandwich (c₀) z (directionAt σ w.2.1.2.1 X).2.1 (h.velocity (directionAt σ w.2.1.2.1 X) z (h.shapeJet φ ψ (directionAt σ w.2.1.2.1 X) X.1 z) (k₀)) =
    Gauge.Shot.sandwich (c₀) z (forward σ w.2.1.2.1 X).2.1
      (h.tangentJet (k₀) z (forward σ w.2.1.2.1 X))
  rw [← flat_direction (w:=w) σ X hX,hz,flat_initial h σ X hX]
  rfl

include hX in
theorem flat_spectrum : spectrum p h hw σ X = p.spectrum h hw σ X := by
  funext k
  change p.factorAt h k * (∫ z in (E₀), obs k (physicalMap p h σ z X) ∂ν₀) =
    p.factorAt h k * (∫ z in (E₀), obs k (p.forwardMap h σ z X) ∂ν₀)
  exact congrArg (_ * ·) (integral_congr_ae ((flat_map p h hw σ X hX).mono
    fun _ hz => congrArg (obs k) hz))

include hX in
theorem flat_variance : varianceRow p h hw σ X = p.varianceRow h hw σ X := by
  rw [varianceRow_eq,p.varianceRow_eq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [flat_map p h hw σ X hX] with z hz
  rw [hz]

end ShapeGauges
end Critical.Shield.Method.Vary
end