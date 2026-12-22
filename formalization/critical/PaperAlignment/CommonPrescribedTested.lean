import PaperAlignment.CommonPrescribedSequence
import PaperAlignment.CommonPrescribedTruncated
import PaperAlignment.CommonPrescribedPathTransport
import PaperAlignment.CommonPrescribedTerminal
import PaperAlignment.CommonPrescribedRms

/-! A trial with countably many sample-wise slope limits at a time,
and increment-dependent second-moment estimates. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedTestedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {Z : Type} [MeasurableSpace Z] {P : ProbabilityMeasure Z}
  {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)} {δ s ρ : ℝ}
  {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
local notation "μ" => (P : Measure Z)

structure BatchTrial (P : ProbabilityMeasure Z) (p : ℝ → Exposure Z hₐ s δ) (ν : Measure Γ)
    (I U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v : State) (hρ : 0 < ρ) (B E n D σ : ℝ) where
  K : ℝ
  R : ℝ
  b : Tangent.Motion Z Γ I U
  L : Z → U →L[ℝ] Operator
  transport : (p 0).Transport (P : Measure Z) b ν L R
  good : Set Z
  meas : MeasurableSet good
  V : Z → Operator
  deriv : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[≠] (0:ℝ)) → ∀ᵐ z ∂(P : Measure Z).restrict good,
    Tendsto (fun j => (u j)⁻¹ • ((p (u j)).bare.V z - (p 0).bare.V z)) atTop (𝓝 (V z))
  final :
    let S := smoothing hₐ s hρ
    let H z := ‖S * ((p 0).motion z v (V z) + L z (b.average ν z)) * S‖
    IntegrableOn H good (P : Measure Z) ∧ (∫ z in good, H z ∂(P : Measure Z)) ≤
      Real.exp (2*s) * D
  crude : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ M : Z → ℝ, MemLp M 2 (P : Measure Z) ∧
    (∀ᵐ z ∂(P : Measure Z), ‖(p t).bare.V z - (p 0).bare.V z‖ ≤ |t| * M z) ∧
    ∀ f : UnitTorusL2, ‖f‖ ≤ E →
    let r := Scalar.price (time s) σ f
    3 * (cost s δ σ B v f 0 ^ 2 +
      (r * (time s/δ)^2)^2 * (∫ z, M z ^ 2 ∂(P : Measure Z)) +
      (r*R)^2 * ν.real univ *
        (∫ u, ‖b.raw u.2 u.1‖^2 ∂(P : Measure Z).prod ν)) ≤ Real.exp (K*n)
  rare : (P : Measure Z).real goodᶜ ≤ Real.exp (-(K+2*(1/10))*n)

theorem batch_test {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ {s : ℝ}, s ≤ 1/100*n →
    ∀ {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)} {δ ρ B D : ℝ}
      (hρ : 0 < ρ), ρ < 1/32 →
    ∀ {x v : State} (p : ℝ → Exposure Z hₐ s δ),
    (∀ᶠ u in 𝓝 (0:ℝ), ∃ g : matrixCube (G (x+u • v)) (1/8),
      (p u).bare.ref.D = (matrixKinetic (G (x+u • v)) g).D) →
    (∀ z, ‖(p 0).bare.V z‖ ≤ B) → StronglyMeasurable (p 0).resolved →
    D ≤ C * Real.exp (-(1-1/100)/4*n) →
    BatchTrial P p ν I U v hρ B E n D ((n^d)⁻¹) →
    ∀ f : UnitTorusL2, ‖f‖ ≤ E →
    Filter.limsup (fun t => dist ((p t).average P ((n^d)⁻¹) f)
      ((p 0).average P ((n^d)⁻¹) f) / |t|) (𝓝[≠] 0) ≤ 2 * Real.exp (-n/10) := by
  filter_upwards [terminal_gain hC hE d 0,
    eventually_gt_atTop (0:ℝ)] with n he hn
  intro s hs Gₐ hₐ δ ρ B D hρ hr x v p hk hb hm hD a f hf
  have hσ : 0 < (n^d)⁻¹ := by positivity
  obtain ⟨hi,hz,hj,hX⟩ := a.transport.admissible hm hσ f
  let σ := (n^d)⁻¹
  let T z := a.L z (a.b.average ν z)
  let S := smoothing hₐ s hρ
  let H z := ‖S * ((p 0).motion z v (a.V z) + T z) * S‖
  let r := Scalar.price (time s) σ f
  have hr' : 0 ≤ r := by unfold r Scalar.price; positivity
  have ht : (∫ z in a.good, r * H z ∂μ) ≤ Real.exp (-n/10) := by
    rw [integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hr') (he le_rfl hs hf)
    exact (a.final.2.trans (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)).trans_eq (by ring)
  rw [two_mul]
  have hw : Real.exp (-(1/10)*n) = Real.exp (-n/10) := by congr 1; ring
  refine le_trans (sequence_rate (f := fun t => (p t).detector σ f)
    (D := (p 0).response σ f (fun z => (p 0).motion z v (a.V z)))
    a.meas (fun t => (p t).integrable f P hσ) hi hz (a.final.1.const_mul r)
    ?_ ?_ ?_ a.rare) (add_le_add ht hw.le)
  · filter_upwards [a.crude,(principal_secant p hk).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t hu he' hn'
    obtain ⟨M,hM,hu',hQ⟩ := hu
    refine ⟨_,?_,cost_rms s δ σ B v f hM hi hj hX (hQ f hf)⟩
    filter_upwards [hu'] with z h
    exact (abs_add_le _ _).trans (add_le_add ((p 0).secant_cost (p t) z f hσ hn' he' (hb z) h) le_rfl)
  · intro u hu
    filter_upwards [a.deriv u hu] with z h
    exact detector_sequence p f hσ hk hu h
  · refine .of_forall fun z => ?_
    unfold response
    rw [← map_add,← Real.norm_eq_abs]
    exact (p 0).detector_smoothed hσ hρ hr z f _

#print axioms batch_test
end Critical.Shield.Prescribed.Exposure
