import PaperAlignment.CommonPrescribedPhysical
import PaperAlignment.CommonPrescribedMotionLaw
import PaperAlignment.CommonPrescribedRms

/-! The terminal implication for the actual physical masks and
the original full noise measure. The Gaussian paths and the trial
estimates are inputs. Cancellation is a conclusion of the paths. -/
noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedTransportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

variable {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]

theorem transport_point_test {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (d k : ℕ) :
    ∀ᶠ n in atTop, ∀ {α s : ℝ}, α ≤ 1/100 → s ≤ α*n →
    ∀ {f : UnitTorusL2}, ‖f‖ ≤ E →
    ∀ {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/128)) {ρ B K : ℝ}
      (hρ : 0 < ρ), ρ < 1/32 →
    ∀ {x v : State} (a : ℝ → Face W φ m (Gₐ := Gₐ) B s)
      {A : Set (Space Ω)} {M : Space Ω → ℝ} {D : Space Ω → Operator}
      {b : Tangent.Motion (Space Ω) Γ I U} {L : Space Ω → U →L[ℝ] Operator} {R : ℝ},
    (a 0).Transport hₐ b ν L R →
    let p t := (a t).view hₐ
    let σ := (n^d)⁻¹
    let S := smoothing (enlarge hₐ (by norm_num : (1:ℝ)/128 ≤ 1/8)) s hρ
    let T z := L z (b.average ν z)
    let r := Scalar.price (time s) σ f
    let c₀ := Exposure.cost s (10*q.setup.δ) σ (a 0).allowance v f 0
    let H z := ‖S * ((p 0).motion z v (D z) + T z) * S‖
    MeasurableSet A →
    (∀ᶠ u in 𝓝 (0:ℝ), (a u).G = G (x+u • v)) →
    MemLp M 2 μ →
    (∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ z ∂μ, ‖(p t).bare.V z - (p 0).bare.V z‖ ≤ |t| * M z) →
    (∀ᵐ z ∂(μ).restrict A, HasDerivAt (fun t => (p t).bare.V z) (D z) 0) →
    IntegrableOn H A μ → (∫ z in A, H z ∂μ) ≤ C*n^k * Real.exp (2*s) * Real.exp (-(1-α)/4*n) →
    3 * (c₀^2 + (r * (time s/(10*q.setup.δ))^2)^2 * (∫ z, M z ^ 2 ∂μ) +
      (r*R)^2 * ν.real univ * (∫ u, ‖b.raw u.2 u.1‖^2 ∂(μ).prod ν)) ≤ Real.exp (K*n) →
    (μ).real Aᶜ ≤ Real.exp (-(K+2*(1/10))*n) →
    Filter.limsup (fun t => dist ((p t).average Q₀ σ f) ((p 0).average Q₀ σ f) / |t|) (𝓝[≠] 0) ≤
      2 * Real.exp (-n/10) := by
  filter_upwards [physical_point_test W φ m hC hE d k, eventually_gt_atTop (0:ℝ)] with n he hn
  intro α s hα hs f hf Gₐ hₐ ρ B K hρ hr x v a A M D b L R tr p σ S T r c₀ H
    hA hk hM hu hd hH ht hQ hp
  have hσ : 0 < σ := by unfold σ; positivity
  obtain ⟨hi,hz,hj,hX⟩ := tr.admissible hσ f
  obtain ⟨hF,hk'⟩ := Exposure.cost_rms s (10*q.setup.δ) σ (a 0).allowance v f hM hi hj hX hQ
  exact he hα hs hf hₐ hρ hr a hA hk (hM.integrable (by norm_num)) hu hd hi hz hH ht hF hk' hp

#print axioms transport_point_test
end Critical.Shield.Prescribed
