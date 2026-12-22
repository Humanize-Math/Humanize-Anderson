import PaperAlignment.ShapeChordPolar

/-! Expected signed Born term expressed by three fixed unsigned lattice sums. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolarMeanOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Gauge.Shot (factor_response waveAt testingAt deltaC)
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
open Outer.Start
open scoped ENNReal

open TwoLoop.Physical Outer.Modulation
local notation "H" => UnitTorusL2
local notation "D₀" => h.shapeJet φ ψ 0 1

open Gauge.Gaussian
open Critical.Shape (sample_segment shapeNoise)
local notation "ε₀" => h.data.i.ε
local notation "𝒘" => Seed.copy W 0
local notation "ρ" => segment φ ψ r₀.val r₀.property
local notation "ℬ" => bilinear (c₀)

open TwoLoop.Return.Difference (shifted)
def signedMode (φ ψ : UnitTorusMollifier) (u ε τ : ℝ) (Q : KineticMatrix) (k : I) :=
  (4*u-1)*shifted ψ ε τ Q k + (4*u-3)*shifted φ ε τ Q k +
    4*(1-2*u)*shifted (middle φ ψ) ε τ Q k

def signedBorn (k : I) (z : ℕ → Ω) :=
  2*(p.bornQuad h ψ k z - p.bornQuad h φ k z)

theorem signed_average (k : I) :
    Integrable (signedBorn p h k) ν₀ ∧
    (∫ z, signedBorn p h k z ∂ν₀) =
      h.data.g^2*signedMode φ ψ r₀.val (ε₀) (c₀).S h.data.G k := by
  have he (η : UnitTorusMollifier) : Integrable (squareProbe p h η k) ν₀ ∧
      (∫ z, squareProbe p h η k z ∂ν₀) = shifted η (ε₀) (c₀).S h.data.G k :=
    energy_mean (c₀) η (𝒘) h.data.i k (fun _ => rfl)
  let A := 4*r₀.val-1
  let B := 4*r₀.val-3
  let C := 4*(1-2*r₀.val)
  have he' : signedBorn p h k =ᵐ[ν₀] fun z =>
      h.data.g^2*(A*squareProbe p h ψ k z + B*squareProbe p h φ k z +
        C*squareProbe p h (middle φ ψ) k z) := born_polarization p h k
  have h₁ := (he ψ).1.const_mul A
  have h₂ := (he φ).1.const_mul B
  have h₃ := (he (middle φ ψ)).1.const_mul C
  have h₄ : Integrable (fun z => A*squareProbe p h ψ k z + B*squareProbe p h φ k z) ν₀ := h₁.add h₂
  refine ⟨((((h₁.add h₂).add h₃).const_mul _).congr he'.symm),?_⟩
  rw [integral_congr_ae he',integral_const_mul,integral_add h₄ h₃,
    integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul,
    (he ψ).2,(he φ).2,(he (middle φ ψ)).2]
  rfl

end ShapeGauges
end Critical.Shield.Method.Vary
end