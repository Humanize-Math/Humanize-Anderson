import PaperAlignment.CommonPhiVarySequence
import PaperAlignment.CommonPhiVaryTest
import PaperAlignment.CommonPhiVaryTrial
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryAllFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {Z : Type} [MeasurableSpace Z] {P : ProbabilityMeasure Z}
  {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)} {δ s ρ : ℝ}
  {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
local notation "μ" => (P : Measure Z)

theorem moving_test_all {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν] {s : ℝ}, s ≤ 1/100*n →
    ∀ {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)} {δ ρ B D : ℝ}
      (hρ : 0 < ρ), ρ < 1/32 →
    ∀ {v : State} (q : Exposure Z hₐ s δ) {H : ℕ → KineticMatrix}
    (hH : ∀ i, matrixCube (H i) (1/8)) (p l : ∀ i, Exposure Z (hH i) s δ) (θ : ℕ → ℝ)
    (b : Tangent.Motion Z Γ I U) (J : Z → U →L[ℝ] Operator) (V : Z → Operator)
    {A : Set Z} {R K Y : ℝ},
    let σ := (n^d)⁻¹
    let S := smoothing hₐ s hρ
    let F z := ‖S * (q.motion z v (V z) + J z (b.average ν z)) * S‖
    let W := R^2 * (ν.real univ * ∫ z, ‖b.raw z.2 z.1‖^2 ∂(μ).prod ν)
    PhiPlane.Approaching H Gₐ →
    Chord θ (fun i => principal (p i).bare.ref) (fun i => principal (l i).bare.ref)
      (principal q.bare.ref) (Lens.jet v) →
    (∀ i, principal (p i).bare.ref = principal (l i).bare.ref + θ i • Lens.jet v) →
    (∀ i z, ‖(l i).bare.V z‖ ≤ B) → StronglyMeasurable q.resolved →
    q.Transport μ b ν J R → IntegrableOn F A μ → (∫ z in A, F z ∂μ) ≤ Real.exp (2*s) * D →
    D ≤ C * Real.exp (-(1-1/100)/4*n) → MeasurableSet A →
    (∀ᵐ z ∂(μ).restrict A, Chord θ (fun i => (p i).bare.V z) (fun i => (l i).bare.V z)
      (q.bare.V z) (V z)) →
    (∀ᶠ i in atTop, ∃ M : Z → ℝ, MemLp M 2 μ ∧
      (∀ z, ‖(p i).bare.V z-(l i).bare.V z‖ ≤ |θ i| * M z) ∧ (∫ z, M z ^ 2 ∂μ) ≤ Y) →
    0 ≤ Y → allowance s δ σ B E Y W v ≤ Real.exp (K*n) →
    (μ).real Aᶜ ≤ Real.exp (-(K+2*(1/10))*n) →
    ∀ f : UnitTorusL2, ‖f‖ ≤ E →
    ∀ᶠ i in atTop, dist ((p i).average P σ f) ((l i).average P σ f) / |θ i| ≤
      3 * Real.exp (-n/10) := by
  filter_upwards [terminal_gain hC hE d 0,eventually_gt_atTop (0:ℝ)] with n he hn
  intro Γ I U _ _ _ _ ν _ s hs Gₐ hₐ δ ρ B D hρ hr v q H hH p l θ b J V A R K Y σ S F W
    hm hp hk hb hq hu hF ht hD hA hv hM hY hB hS f hf
  have hσ : 0 < σ := by unfold σ; positivity
  obtain ⟨hi,hz,hj,hX⟩ := hu.admissible hq hσ f
  let r := Scalar.price (time s) σ f
  have hr' : 0 ≤ r := by unfold r Scalar.price; positivity
  have ht' : (∫ z in A, r * F z ∂μ) ≤ Real.exp (-n/10) := by
    rw [integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hr') (he le_rfl hs hf)
    exact (ht.trans (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)).trans_eq (by ring)
  have hW : 0 ≤ W := by
    have hh : 0 ≤ ∫ z, ‖b.raw z.2 z.1‖^2 ∂(μ).prod ν := integral_nonneg fun _ => sq_nonneg _
    unfold W
    positivity
  have h : ∀ᶠ i in atTop, dist ((p i).average P σ f) ((l i).average P σ f) / |θ i| ≤
      (∫ z in A, r * F z ∂μ) + Real.exp (-n/10) + Real.exp (-(1/10)*n) := by
    refine moving_sequence_rate (f:=fun i => (p i).detector σ f) (g:=fun i => (l i).detector σ f)
      (D:=q.response σ f (fun z => q.motion z v (V z))) hA
      (fun i => (p i).integrable f P hσ) (fun i => (l i).integrable f P hσ)
      hi hz (hF.const_mul r) ?_ ?_ ?_ hS (Real.exp_pos _)
    · filter_upwards [hM,hp.ne] with i h hi'
      obtain ⟨M,hM',hu',hb'⟩ := h
      have hh := paid hY hW s δ σ B R v hf hb' rfl
      refine ⟨_,?_,cost_rms s δ σ B v f hM' hi hj hX ?_⟩
      · exact .of_forall fun z => (abs_add_le _ _).trans (add_le_add
          ((l i).secant_cost (p i) z f hσ hi' (hk i) (hb i z) (hu' z)) le_rfl)
      rw [mul_assoc ((r*R)^2)]
      exact hh.trans hB
    · filter_upwards [hv] with z h
      have hd := (moving_detector hm q z p l hσ f hp h).vel
      exact hd.congr fun i => by rw [smul_eq_mul,div_eq_inv_mul]
    refine .of_forall fun z => ?_
    unfold response
    rw [← map_add,← Real.norm_eq_abs]
    exact q.detector_smoothed hσ hρ hr z f _
  filter_upwards [h] with i hi'
  refine hi'.trans ?_
  rw [show -(1/10)*n = -n/10 by ring]
  linarith only [ht']

end Critical.Shield.Prescribed.Exposure
