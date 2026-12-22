import PaperAlignment.CommonPrescribedPoint
import PaperAlignment.CommonPrescribedGain
import PaperAlignment.CommonPrescribedException

/-! Conditional end-test estimate for a fixed arbitrary screening
matrix and a moving principal part.  All differentiability, cancellation
and tail assumptions on the trial are displayed in the statement. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedTerminalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {Z : Type} [MeasurableSpace Z] {P : ProbabilityMeasure Z}
local notation "μ" => (P : Measure Z)

theorem terminal_point_test {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (d k : ℕ) :
    ∀ᶠ n in atTop, ∀ {α s : ℝ}, α ≤ 1/100 → s ≤ α*n →
    ∀ {f : UnitTorusL2}, ‖f‖ ≤ E →
    ∀ {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)} {δ ρ B K : ℝ}
      (hρ : 0 < ρ), ρ < 1/32 →
    ∀ {x v : State} (p : ℝ → Exposure Z hₐ s δ) {A : Set Z} {M : Z → ℝ} {D T : Z → Operator},
    let σ := (n^d)⁻¹
    let S := smoothing hₐ s hρ
    let F z := cost s δ σ B v f (M z) + |(p 0).response σ f T z|
    let H z := ‖S * ((p 0).motion z v (D z) + T z) * S‖
    MeasurableSet A →
    (∀ᶠ u in 𝓝 (0:ℝ), ∃ h : matrixCube (G (x+u • v)) (1/8),
      (p u).bare.ref.D = (matrixKinetic (G (x+u • v)) h).D) →
    (∀ᵐ z ∂μ, ‖(p 0).bare.V z‖ ≤ B) → Integrable M μ →
    (∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ z ∂μ, ‖(p t).bare.V z - (p 0).bare.V z‖ ≤ |t| * M z) →
    (∀ᵐ z ∂(μ).restrict A, HasDerivAt (fun t => (p t).bare.V z) (D z) 0) →
    Integrable ((p 0).response σ f T) μ → (∫ z, (p 0).response σ f T z ∂μ) = 0 →
    IntegrableOn H A μ → (∫ z in A, H z ∂μ) ≤ C*n^k * Real.exp (2*s) * Real.exp (-(1-α)/4*n) →
    Integrable (fun z => F z ^ 2) μ → (∫ z, F z ^ 2 ∂μ) ≤ Real.exp (K*n) →
    (μ).real Aᶜ ≤ Real.exp (-(K+2*(1/10))*n) →
    Filter.limsup (fun t => dist ((p t).average P σ f) ((p 0).average P σ f) / |t|) (𝓝[≠] 0) ≤
      2 * Real.exp (-n/10) := by
  filter_upwards [terminal_gain hC hE d k,eventually_gt_atTop (0:ℝ)] with n he hn
  intro α s hα hs f hf Gₐ hₐ δ ρ B K hρ hr x v p A M D T σ S F H
    hA hk hb hM hu hd hi hz hH ht hF hj hp
  have hσ : 0 < σ := by unfold σ; positivity
  have hC' : Integrable (fun z => cost s δ σ B v f (M z)) μ := by
    unfold cost
    exact ((integrable_const _).add (hM.mul_const _)).const_mul _
  have hF' : Integrable F μ := hC'.add hi.abs
  have hv := exceptional_cost (c := 1/10) hF' hF hj hp
  rw [show -(1/10)*n = -n/10 by ring] at hv
  rw [two_mul]
  refine (point_test p f hσ hρ hr hA hk hb hM hu hd hi hz hH (.of_forall fun _ => le_rfl)).trans
    (add_le_add ?_ hv)
  exact (mul_le_mul_of_nonneg_left ht (by unfold Scalar.price;positivity)).trans (he hα hs hf)

#print axioms terminal_point_test
end Critical.Shield.Prescribed.Exposure
