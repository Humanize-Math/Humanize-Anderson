import PaperAlignment.CommonPrescribedFace
import PaperAlignment.CommonPrescribedTerminal

/-! The terminal implication for the actual physical masks and
the original full noise measure. The trial estimates are hypotheses
of this local implication. -/
noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

theorem physical_point_test {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (d k : ℕ) :
    ∀ᶠ n in atTop, ∀ {α s : ℝ}, α ≤ 1/100 → s ≤ α*n →
    ∀ {f : UnitTorusL2}, ‖f‖ ≤ E →
    ∀ {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/128)) {ρ B K : ℝ}
      (hρ : 0 < ρ), ρ < 1/32 →
    ∀ {x v : State} (a : ℝ → Face W φ m (Gₐ := Gₐ) B s)
      {A : Set (Space Ω)} {M : Space Ω → ℝ} {D T : Space Ω → Operator},
    let p t := (a t).view hₐ
    let σ := (n^d)⁻¹
    let S := smoothing (enlarge hₐ (by norm_num : (1:ℝ)/128 ≤ 1/8)) s hρ
    let F z := Exposure.cost s (10*q.setup.δ) σ (a 0).allowance v f (M z) +
      |(p 0).response σ f T z|
    let H z := ‖S * ((p 0).motion z v (D z) + T z) * S‖
    MeasurableSet A →
    (∀ᶠ u in 𝓝 (0:ℝ), (a u).G = G (x+u • v)) →
    Integrable M μ →
    (∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ z ∂μ, ‖(p t).bare.V z - (p 0).bare.V z‖ ≤ |t| * M z) →
    (∀ᵐ z ∂(μ).restrict A, HasDerivAt (fun t => (p t).bare.V z) (D z) 0) →
    Integrable ((p 0).response σ f T) μ → (∫ z, (p 0).response σ f T z ∂μ) = 0 →
    IntegrableOn H A μ → (∫ z in A, H z ∂μ) ≤ C*n^k * Real.exp (2*s) * Real.exp (-(1-α)/4*n) →
    Integrable (fun z => F z ^ 2) μ → (∫ z, F z ^ 2 ∂μ) ≤ Real.exp (K*n) →
    (μ).real Aᶜ ≤ Real.exp (-(K+2*(1/10))*n) →
    Filter.limsup (fun t => dist ((p t).average Q₀ σ f) ((p 0).average Q₀ σ f) / |t|) (𝓝[≠] 0) ≤
      2 * Real.exp (-n/10) := by
  filter_upwards [Exposure.terminal_point_test (P := Q₀) hC hE d k] with n he
  intro α s hα hs f hf Gₐ hₐ ρ B K hρ hr x v a A M D T p σ S F H
    hA hk hM hu hd hi hz hH ht hF hj hp
  have ha : ∀ᶠ u in 𝓝 (0:ℝ), ∃ h : matrixCube (G (x+u • v)) (1/8),
      (p u).bare.ref.D = (matrixKinetic (G (x+u • v)) h).D := by
    filter_upwards [hk] with u hu
    rw [← hu]
    exact ⟨_,(a u).symbol hₐ⟩
  exact he hα hs hf hρ hr p hA ha (.of_forall ((a 0).bound hₐ)) hM hu hd hi hz hH ht hF hj hp

#print axioms physical_point_test
end Critical.Shield.Prescribed
