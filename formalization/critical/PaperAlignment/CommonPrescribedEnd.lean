import PaperAlignment.CommonPrescribedPathTransport
import PaperAlignment.CommonPrescribedTerminal
import PaperAlignment.CommonPrescribedRms

/-! The terminal data for a trial depend only on the physical and
Gaussian paths and the last bound D. No scalar test derivative is
included in the inputs. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedEndFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {Z : Type} [MeasurableSpace Z] {P : ProbabilityMeasure Z}
  {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)} {δ s ρ : ℝ}
  {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
local notation "μ" => (P : Measure Z)

structure LastTrial (P : ProbabilityMeasure Z) (p : ℝ → Exposure Z hₐ s δ) (ν : Measure Γ)
    (I U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v : State) (hρ : 0 < ρ) (B E n D σ : ℝ) where
  K : ℝ
  R : ℝ
  b : Tangent.Motion Z Γ I U
  L : Z → U →L[ℝ] Operator
  transport : (p 0).Transport (P : Measure Z) b ν L R
  good : Set Z
  meas : MeasurableSet good
  M : Z → ℝ
  V : Z → Operator
  finite : MemLp M 2 (P : Measure Z)
  lip : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ z ∂(P : Measure Z),
    ‖(p t).bare.V z - (p 0).bare.V z‖ ≤ |t| * M z
  deriv : ∀ᵐ z ∂(P : Measure Z).restrict good, HasDerivAt (fun t => (p t).bare.V z) (V z) 0
  final :
    let S := smoothing hₐ s hρ
    let H z := ‖S * ((p 0).motion z v (V z) + L z (b.average ν z)) * S‖
    IntegrableOn H good (P : Measure Z) ∧ (∫ z in good, H z ∂(P : Measure Z)) ≤
      Real.exp (2*s) * D
  crude : ∀ f : UnitTorusL2, ‖f‖ ≤ E →
    let r := Scalar.price (time s) σ f
    3 * (cost s δ σ B v f 0 ^ 2 +
      (r * (time s/δ)^2)^2 * (∫ z, M z ^ 2 ∂(P : Measure Z)) +
      (r*R)^2 * ν.real univ *
        (∫ u, ‖b.raw u.2 u.1‖^2 ∂(P : Measure Z).prod ν)) ≤ Real.exp (K*n)
  rare : (P : Measure Z).real goodᶜ ≤ Real.exp (-(K+2*(1/10))*n)

theorem last_test {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ {s : ℝ}, s ≤ 1/100*n →
    ∀ {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)} {δ ρ B D : ℝ}
      (hρ : 0 < ρ), ρ < 1/32 →
    ∀ {x v : State} (p : ℝ → Exposure Z hₐ s δ),
    (∀ᶠ u in 𝓝 (0:ℝ), ∃ g : matrixCube (G (x+u • v)) (1/8),
      (p u).bare.ref.D = (matrixKinetic (G (x+u • v)) g).D) →
    (∀ z, ‖(p 0).bare.V z‖ ≤ B) → StronglyMeasurable (p 0).resolved →
    D ≤ C * Real.exp (-(1-1/100)/4*n) →
    LastTrial P p ν I U v hρ B E n D ((n^d)⁻¹) →
    ∀ f : UnitTorusL2, ‖f‖ ≤ E →
    Filter.limsup (fun t => dist ((p t).average P ((n^d)⁻¹) f)
      ((p 0).average P ((n^d)⁻¹) f) / |t|) (𝓝[≠] 0) ≤ 2 * Real.exp (-n/10) := by
  filter_upwards [terminal_point_test (P := P) hC hE d 0,
    eventually_gt_atTop (0:ℝ)] with n he hn
  intro s hs Gₐ hₐ δ ρ B D hρ hr x v p hk hb hm hD a f hf
  have hσ : 0 < (n^d)⁻¹ := by positivity
  obtain ⟨hi,hz,hj,hX⟩ := a.transport.admissible hm hσ f
  obtain ⟨hF,hk'⟩ := cost_rms s δ ((n^d)⁻¹) B v f a.finite hi hj hX (a.crude f hf)
  refine he le_rfl hs hf hρ hr p a.meas hk (.of_forall hb) (a.finite.integrable (by norm_num))
    a.lip a.deriv hi hz a.final.1 ?_ hF hk' a.rare
  exact (a.final.2.trans (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)).trans_eq (by ring)

#print axioms last_test
end Critical.Shield.Prescribed.Exposure
