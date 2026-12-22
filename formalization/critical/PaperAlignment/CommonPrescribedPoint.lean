import PaperAlignment.CommonPrescribedSecant
import PaperAlignment.CommonPrescribedDominated

/-! Fixed-screen differentiation with exceptional samples and a
zero-mean correction.  The estimates for the underlying directions
are kept separate from this passage to the test. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedPointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {Z : Type} [MeasurableSpace Z] {s δ σ ρ B : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)} (p : ℝ → Exposure Z hₐ s δ) (f : UnitTorusL2)
  (hs : 0 < σ) (hρ : 0 < ρ) (hr : ρ < 1/32)
  {x v : State} {P : ProbabilityMeasure Z}
local notation "S" => smoothing hₐ s hρ
local notation "μ" => (P : Measure Z)

theorem principal_secant
    (hk : ∀ᶠ u in 𝓝 (0:ℝ), ∃ h : matrixCube (G (x+u • v)) (1/8),
      (p u).bare.ref.D = (matrixKinetic (G (x+u • v)) h).D) :
    ∀ᶠ u in 𝓝 (0:ℝ),
      Lens.principal (p u).bare.ref = Lens.principal (p 0).bare.ref + u • Lens.jet v := by
  obtain ⟨h,hh⟩ : ∃ h : matrixCube (G x) (1/8),
      (p 0).bare.ref.D = (matrixKinetic (G x) h).D := by
    simpa only [zero_smul,add_zero] using hk.self_of_nhds
  have he : Lens.principal (p 0).bare.ref = Lens.principal (matrixKinetic (G x) h) := by
    ext z : 1
    rw [Lens.principal_apply,hh,Lens.principal_apply]
  filter_upwards [hk] with r hr'
  obtain ⟨hu,hh'⟩ := hr'
  rw [he,← affine_principal x v r h hu]
  ext z : 1
  rw [Lens.principal_apply,hh',Lens.principal_apply]

def response (y : Exposure Z hₐ s δ) (σ : ℝ) (f : UnitTorusL2) (T : Z → Operator) (z : Z) :=
  fderiv ℝ (reading hₐ s σ f) (y.resolved z) (T z)

include hs hr in
theorem point_test {A : Set Z} {M H : Z → ℝ} {D T : Z → Operator}
    (hA : MeasurableSet A)
    (hk : ∀ᶠ u in 𝓝 (0:ℝ), ∃ h : matrixCube (G (x+u • v)) (1/8),
      (p u).bare.ref.D = (matrixKinetic (G (x+u • v)) h).D)
    (hb : ∀ᵐ z ∂μ, ‖(p 0).bare.V z‖ ≤ B)
    (hM : Integrable M μ)
    (hu : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ z ∂μ, ‖(p t).bare.V z - (p 0).bare.V z‖ ≤ |t| * M z)
    (hd : ∀ᵐ z ∂(μ).restrict A, HasDerivAt (fun t => (p t).bare.V z) (D z) 0)
    (hi : Integrable ((p 0).response σ f T) μ)
    (hz : (∫ z, (p 0).response σ f T z ∂μ) = 0)
    (hH : IntegrableOn H A μ)
    (ht : ∀ᵐ z ∂(μ).restrict A, ‖S * ((p 0).motion z v (D z) + T z) * S‖ ≤ H z) :
    Filter.limsup (fun t => dist ((p t).average P σ f) ((p 0).average P σ f) / |t|) (𝓝[≠] 0) ≤
      Scalar.price (time s) σ f * (∫ z in A, H z ∂μ) +
        ∫ z in Aᶜ, cost s δ σ B v f (M z) + |(p 0).response σ f T z| ∂μ := by
  have hC : Integrable (fun z => cost s δ σ B v f (M z)) μ := by
    unfold cost
    exact ((integrable_const _).add (hM.mul_const _)).const_mul _
  rw [← integral_const_mul]
  refine point_rate (f := fun t => (p t).detector σ f) (D := (p 0).response σ f (fun z => (p 0).motion z v (D z)))
    hA (fun t => (p t).integrable f P hs) hi hz hC (hH.const_mul _) ?_ ?_ ?_
  · filter_upwards [hu,(principal_secant p hk).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht he hn
    filter_upwards [hb,ht] with z h₁ h₂
    exact (p 0).secant_cost (p t) z f hs hn he h₁ h₂
  · filter_upwards [hd] with z h
    exact detector_along z p f hs hk h
  · filter_upwards [ht] with z h
    unfold response
    rw [← map_add,← Real.norm_eq_abs]
    exact ((p 0).detector_smoothed hs hρ hr z f _).trans
      (mul_le_mul_of_nonneg_left h (by unfold Scalar.price;positivity))

#print axioms point_test
end Critical.Shield.Prescribed.Exposure
