import PaperAlignment.ShapeChordBorn
import PaperAlignment.ShapeChordInsertion
import Critical.OriginJetIntegral

/-! Price of the signed residual through the two unsigned heat tests and the sparse local bills. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordBillOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Gauge.Shot (Paid)
local notation "ν₁" => Seed.product P

theorem signed_charge (j : ℕ) (σ : ℝ) (z : ℕ → Ω) :
    h.totalBill σ j z * (σ^2*(Room.signedGain m j * ‖(D₀) z‖)) ≤
      Room.signedGain m j * (h.jetBill ψ σ j z + h.jetBill φ σ j z) := by
  rw [source_signed h z,norm_neg]
  have h₀ := (norm_sub_le _ _).trans (add_le_add (h.fresh_bound ψ z) (h.fresh_bound φ z))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₀ (Room.signedGain_nonneg m j)) (sq_nonneg _))
    (h.totalBill_nn σ j z)).trans_eq ?_
  unfold Room.jetBill
  ring

theorem signed_price {σ R R' : ℝ}
    (hj : (k₀) < F.grid.k) (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (c₀).S = σ^2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (hu' : Paid (ν₁) (p.shortWave h ψ k) R)
    (hd' : Paid (ν₁) (p.shortWave h φ k) R)
    (h₁ : Paid (ν₁) (h.jetBill ψ σ (k₀)) R')
    (h₂ : Paid (ν₁) (h.jetBill φ σ (k₀)) R') :
    Paid (ν₁) (fun z => signedResidual p h σ (-k) z - 2*signedResidual p h σ 0 z +
      signedResidual p h σ k z) ((R+R)+Room.signedGain m (k₀)*(R'+R')) := by
  let S := h.safe (k₀)
  let Y := S.indicator (fun z => (deltaC (signedInsertion p h) k z).re)
  have he : Paid (ν₁) Y (Room.signedGain m (k₀)*(R'+R')) := by
    refine ((h₁.add h₂).mul (Room.signedGain_nonneg m (k₀))).mono (.of_forall fun z => ?_)
    by_cases hS : z ∈ S
    · have hcost : ‖deltaC (signedInsertion p h) k z‖ ≤ _ :=
        h.signed_insertion (D₀) hj p.arc hs hu hπ ht k hk z
      unfold Y
      rw [indicator_of_mem hS]
      exact ((Complex.abs_re_le_norm _).trans (hcost.trans (signed_charge h (k₀) σ z))).trans
        (le_abs_self _)
    · rw [show Y z = 0 from indicator_of_not_mem hS _,abs_zero]
      exact abs_nonneg _
  refine ((hu'.sub hd').sub he).mono (.of_forall fun z => ?_)
  rw [signed_split p h σ k z]

end ShapeGauges
end Critical.Shield.Method.Vary
end