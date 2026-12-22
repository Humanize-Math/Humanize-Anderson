import PaperAlignment.CommonPrescribedTested

/-! A single exceptional-set threshold works for every test of a
given norm. The threshold is expressed in terms of physical data
and the Gaussian energy. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {Z : Type} [MeasurableSpace Z] {P : ProbabilityMeasure Z}
  {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)} {δ s ρ : ℝ}
  {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
local notation "μ" => (P : Measure Z)

def allowance (s δ σ B E A W : ℝ) (v : State) :=
  let r := E^2 * (σ⁻¹)^2 * (4/time s)^2
  let J := (time s / δ) * (8*‖kinetic v‖ * (1+(1+time s*B)/δ))
  1 + r^2 * (3*(J^2 + (time s/δ)^4*A + W))

theorem allowance_pos {A W : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) (s δ σ B E : ℝ) (v : State) :
    0 < allowance s δ σ B E A W v := by
  unfold allowance
  dsimp only
  positivity

theorem paid {A W E M Q : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W)
    (s δ σ B R : ℝ) (v : State) {f : UnitTorusL2} (hf : ‖f‖ ≤ E)
    (hM : M ≤ A) (hQ : R^2*Q = W) :
    let r := Scalar.price (time s) σ f
    3 * (cost s δ σ B v f 0 ^ 2 + (r * (time s/δ)^2)^2 * M + (r * R)^2 * Q)
      ≤ allowance s δ σ B E A W v := by
  intro r
  let r' := E^2 * (σ⁻¹)^2 * (4/time s)^2
  let J := (time s / δ) * (8*‖kinetic v‖ * (1+(1+time s*B)/δ))
  have hr : r ≤ r' := by
    unfold r r' Scalar.price
    rw [← mul_assoc]
    gcongr
  have he : cost s δ σ B v f 0 = r * J := by unfold r J cost; ring
  rw [he]
  refine (le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hM (sq_nonneg _))) le_rfl) (by norm_num : (0:ℝ) ≤ 3)) ?_)
  rw [show 3*((r*J)^2 + (r*(time s/δ)^2)^2*A + (r*R)^2*Q) =
      r^2 * (3*(J^2 + (time s/δ)^4*A + W)) by rw [← hQ];ring]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold r Scalar.price; positivity)
    hr 2) (by positivity)).trans (le_add_of_nonneg_left zero_le_one)

structure RegularTrial (P : ProbabilityMeasure Z) (p : ℝ → Exposure Z hₐ s δ) (ν : Measure Γ)
    (I U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v : State) (hρ : 0 < ρ) (B E n D σ A : ℝ) where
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
  rare :
    let W := R^2 * (ν.real univ *
      ∫ u, ‖b.raw u.2 u.1‖^2 ∂(P : Measure Z).prod ν)
    (P : Measure Z).real goodᶜ * allowance s δ σ B E A W v ≤ Real.exp (-n/5)

variable {p : ℝ → Exposure Z hₐ s δ} {v : State} {hρ : 0 < ρ} {B E n D σ A : ℝ}

def RegularTrial.batch (d : RegularTrial P p ν I U v hρ B E n D σ A)
    (hn : 0 < n) (hA : 0 ≤ A)
    (hu : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ M : Z → ℝ, MemLp M 2 μ ∧
      (∀ z, ‖(p t).bare.V z - (p 0).bare.V z‖ ≤ |t| * M z) ∧ (∫ z, M z ^ 2 ∂μ) ≤ A) :
    BatchTrial P p ν I U v hρ B E n D σ := by
  let I₀ := ∫ u, ‖d.b.raw u.2 u.1‖^2 ∂(μ).prod ν
  let W := d.R^2 * (ν.real univ * I₀)
  let Y := allowance s δ σ B E A W v
  let K := Real.log Y/n
  have hi : 0 ≤ I₀ := integral_nonneg fun _ => sq_nonneg _
  have hW : 0 ≤ W := by unfold W; positivity
  have hy : 0 < Y := allowance_pos hA hW _ _ _ _ _ _
  have he : Real.exp (K*n) = Y := by
    rw [show K*n = Real.log Y from div_mul_cancel₀ _ hn.ne',Real.exp_log hy]
  refine ⟨K,d.R,d.b,d.L,d.transport,d.good,d.meas,d.V,d.deriv,d.final,?_,?_⟩
  · filter_upwards [hu] with t ht
    obtain ⟨M,hm,h,hb⟩ := ht
    refine ⟨M,hm,.of_forall h,?_⟩
    intro f hf r
    rw [he,mul_assoc ((r*d.R)^2)]
    exact paid hA hW s δ σ B d.R v hf hb rfl
  · rw [show -(K+2*(1/10))*n = -n/5 - K*n by ring,Real.exp_sub,he,le_div_iff₀ hy]
    exact d.rare

#print axioms RegularTrial.batch
end Critical.Shield.Prescribed.Exposure
