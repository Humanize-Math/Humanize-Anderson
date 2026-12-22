import PaperAlignment.ShapeChordPolarMean
import PaperAlignment.ShapeChordBill

/-! The physical mean response minus the signed lattice sum has a quantitative residual bound. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolarReadOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Gauge.Shot (Paid)
local notation "ν₁" => Seed.product P

theorem signed_integral (σ : ℝ) (k : I) :
    Integrable (signedResidual p h σ k) ν₀ ∧
    (∫ z, signedResidual p h σ k z ∂ν₀) =
      spectrum p h hw σ (1,0,0,0) k -
      h.data.g^2*signedMode φ ψ r₀.val (ε₀) (c₀).S h.data.G k := by
  obtain ⟨hl,hu⟩ := signed_average p h k
  have hh := (obs k).integrable_comp (finite_physical p h hw σ (1,0,0,0))
  have hr : IntegrableOn (signedRead p h σ k) (E₀) ν₀ := hh.const_mul _
  have hE : MeasurableSet (E₀) := h.safe_meas p.bound
  have hi := (integrable_indicator_iff hE).mpr hr
  refine ⟨hi.sub hl,?_⟩
  change (∫ z, (E₀).indicator (signedRead p h σ k) z - signedBorn p h k z ∂ν₀) = _
  rw [integral_sub hi hl,integral_indicator hE,hu]
  unfold signedRead
  rw [integral_const_mul]
  rfl

theorem signed_difference {R : ℝ} (σ : ℝ) (k : I)
    (ht : Paid (ν₁) (fun z => signedResidual p h σ (-k) z - 2*signedResidual p h σ 0 z +
      signedResidual p h σ k z) R) :
    let a (k) := spectrum p h hw σ (1,0,0,0) k -
      h.data.g^2*signedMode φ ψ r₀.val (ε₀) (c₀).S h.data.G k
    |2*a 0-a k-a (-k)| ≤ R := by
  intro a
  have he (k) := signed_integral p h hw σ k
  have hv := ht.integral
  have hi' : Integrable (fun z => signedResidual p h σ (-k) z -
      2*signedResidual p h σ 0 z) ν₀ := (he (-k)).1.sub ((he 0).1.const_mul 2)
  rw [integral_add hi' (he k).1,
    integral_sub (he (-k)).1 ((he 0).1.const_mul 2),integral_const_mul,
    (he (-k)).2,(he 0).2,(he k).2] at hv
  change |a (-k)-2*a 0+a k| ≤ R at hv
  rwa [show 2*a 0-a k-a (-k) = -(a (-k)-2*a 0+a k) by ring,abs_neg]

theorem signed_project {σ R R' : ℝ}
    (hj : (k₀) < F.grid.k) (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (c₀).S = σ^2)
    (hu' : ∀ k : I, squareSum (periodicFrequency 1 k) ≤ 128 →
      Paid (ν₁) (p.shortWave h ψ k) R)
    (hd' : ∀ k : I, squareSum (periodicFrequency 1 k) ≤ 128 →
      Paid (ν₁) (p.shortWave h φ k) R)
    (h₁ : Paid (ν₁) (h.jetBill ψ σ (k₀)) R')
    (h₂ : Paid (ν₁) (h.jetBill φ σ (k₀)) R') :
    ‖kineticRow p h hw σ (1,0,0,0) -
      h.data.g^2 • Match.project (signedMode φ ψ r₀.val (ε₀) (c₀).S h.data.G)‖ ≤
      (R+R)+Room.signedGain m (k₀)*(R'+R') := by
  rw [kineticRow,LinearMap.comp_apply,← map_smul,← map_sub]
  exact Gauge.project_small fun k hk =>
    signed_difference p h hw σ k (signed_price p h hj hs hu hπ ht k hk
      (hu' k hk) (hd' k hk) h₁ h₂)

end ShapeGauges
end Critical.Shield.Method.Vary
end