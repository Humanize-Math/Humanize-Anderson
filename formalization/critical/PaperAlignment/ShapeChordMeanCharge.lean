import PaperAlignment.ShapeChordOneMask
import PaperAlignment.ShapeChordNoZero
import PaperAlignment.ShapeChordMeanWave
import PaperAlignment.ShapeChordBill

/-! First signed scalar column after cancelling the free zero mode. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordMeanChargeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Gauge.Shot (quadratic signedRemainder sandwiched)
local notation "ε₀" => h.data.i.ε
local notation "𝒘" => Seed.copy W 0

theorem signed_mean_split (σ : ℝ) :
    ∀ᵐ z ∂ν₀, (c₀).S * signedRead p h σ 0 z =
      signedRemainder (c₀) (h.fresh ψ) z - signedRemainder (c₀) (h.fresh φ) z -
      (c₀).S * (signedInsertion p h 0 z).re := by
  filter_upwards [signed_slot_zero φ ψ (𝒘) h.data.i h.data.g] with z hz
  have he : quadratic (h.fresh ψ z) (e 0) = quadratic (h.fresh φ z) (e 0) := by
    rw [quadratic,quadratic,h.fresh_symm,h.fresh_symm]
    exact hz
  rw [signed_read p h σ 0 z,signedRemainder,signedRemainder,he]
  simp only [Gauge.Shot.freshQuad,sandwiched,quadratic]
  ring

theorem signed_mean_price {σ R R' : ℝ}
    (hj : (k₀) < F.grid.k) (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (c₀).S = σ^2)
    (hu' : Paid (ν₁) (signedRemainder (c₀) (h.fresh ψ)) R)
    (hd' : Paid (ν₁) (signedRemainder (c₀) (h.fresh φ)) R)
    (h₁ : Paid (ν₁) (h.jetBill ψ σ (k₀)) R')
    (h₂ : Paid (ν₁) (h.jetBill φ σ (k₀)) R') :
    |massRow p h hw σ (1,0,0,0)| ≤ ((R+R)+Room.signedGain m (k₀)*(R'+R')) := by
  have he : Paid (ν₁) (fun z => (c₀).S*(signedInsertion p h 0 z).re)
      (Room.signedGain m (k₀)*(R'+R')) := by
    refine ((h₁.add h₂).mul (Room.signedGain_nonneg m (k₀))).mono (.of_forall fun z => ?_)
    have hcost : ‖signedInsertion p h 0 z‖ ≤ _ :=
      h.signed_point (D₀) hj p.arc hs hu hπ ht z
    rw [abs_mul,abs_of_pos (c₀).positive,ht]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hcost)
      (sq_nonneg _)).trans ?_
    rw [mul_left_comm (σ^2)]
    exact (signed_charge h (k₀) σ z).trans (le_abs_self _)
  have he' : Paid (ν₁) (fun z => (c₀).S * signedRead p h σ 0 z)
      ((R+R)+Room.signedGain m (k₀)*(R'+R')) := by
    refine ((hu'.sub hd').sub he).mono ?_
    filter_upwards [signed_mean_split p h σ] with z hz
    rw [hz]
  have hE : MeasurableSet (E₀) := h.safe_meas p.bound
  have hf := (he'.restrict (E₀)).integral
  rw [integral_indicator hE,integral_const_mul] at hf
  unfold signedRead at hf
  rw [integral_const_mul] at hf
  rw [massRow_eq]
  exact hf

end ShapeGauges
end Critical.Shield.Method.Vary
end