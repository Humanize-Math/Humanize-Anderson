import Critical.TangentObservation
import Critical.TangentMatrix
import Critical.TangentExceptional
import Critical.TangentStrict

/-! A moving-base estimate for one comparison. No derivative on a bad
sample is used. Good samples are charged to the last block and the full
Gaussian displacement has vanishing expectation. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology

set_option maxHeartbeats 650000

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Observation (μ : Measure Ω) (f : E → Ω → ℝ) (x v : E)
    (n c η r D : ℝ) where
  good : Set Ω
  meas : MeasurableSet good
  differential : Ω → E →L[ℝ] ℝ
  regular : ∀ᵐ z ∂μ.restrict good, HasStrictFDerivAt (fun y => f y z) (differential z) x
  motion : Ω → ℝ
  major : Ω → ℝ
  int : ∀ y, Integrable (f y) μ
  deriv : Integrable (fun z => differential z v) μ
  move : Integrable motion μ
  zero : (∫ z, motion z ∂μ) = 0
  finite : Integrable major μ
  crude : ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ᵐ z ∂μ,
    |quotient f v (fun z => differential z v) p z + motion z| ≤ major z
  K : ℝ
  square : Integrable (fun z => major z ^ 2) μ
  cost : (∫ z, major z ^ 2 ∂μ) ≤ Real.exp (K*n)
  failure : μ.real goodᶜ ≤ Real.exp (-(K+2*c)*n)
  Y : Ω → ℝ
  moment : Integrable Y μ
  positive : ∀ᵐ z ∂μ, 0 ≤ Y z
  read : ∀ᵐ z ∂μ.restrict good, |differential z v + motion z| ≤ η⁻¹^2 * Y z
  block : (∫ z, Y z ∂μ) ≤ r⁻¹^6 * D

variable {μ : Measure Ω} {f : E → Ω → ℝ} {x v : E} {C n B c η r D M : ℝ}

def Observation.window (o : Observation μ f x v n c η r D) : Window μ f x v where
  good := o.good
  meas := o.meas
  d z := o.differential z v
  motion := o.motion
  major := o.major
  int := o.int
  deriv := o.deriv
  move := o.move
  zero := o.zero
  finite := o.finite
  classical_limit := o.regular.mono (fun _ hz => quotient_limit hz rfl)
  uniform := o.crude

theorem Observation.compare [IsFiniteMeasure μ] (o : Observation μ f x v n c η r D)
    (hd : η⁻¹^2 * r⁻¹^6 * D ≤ M*Real.exp (-c*n)) :
    Secant.Direction (fun y => ∫ z, f y z ∂μ) x v ((M+2)*Real.exp (-c*n)) := by
  refine o.window.compare (sq_nonneg η⁻¹) o.square o.cost o.failure o.Y o.moment
    o.positive o.read ?_
  rw [mul_assoc] at hd
  exact (mul_le_mul_of_nonneg_left o.block (sq_nonneg _)).trans hd

theorem Geometry.compare [FiniteDimensional ℝ F] [IsFiniteMeasure μ]
    (p : Geometry C n B) (h : Ready C n B) (t : MatrixTrial F (p.budget h) p.size)
    {flat d : ℝ} (hf : |flat + d*(p.g^2)^2| ≤ C*(p.g^2)^2*n^(-1/50:ℝ))
    {a b k : ℝ} (hs : p.s 0 ≤ Real.exp (-a*n)) (hr : Real.exp (-b*n) ≤ p.s p.J)
    (hη : Real.exp (-k*n) ≤ η) (hc : 2*k + 6*b + c ≤ (a-b)/4)
    (move : Data F → E)
    (ho : ∀ z, t.endpoint (1,z) = 0 →
      Nonempty (Observation μ f x (move z) n c η (p.s p.J) ((t.series 1 z).D p.J))) :
    ∃ z, t.endpoint (1,z) = 0 ∧
      |flat + p.g*z.2.1 + d*(p.g^2)^2| ≤ cost C*(p.g^2)^2*n^(-1/200:ℝ) ∧
      ‖z.2.2‖ ≤ 184*(1+C)*p.g^2*n^(-1/200:ℝ) ∧
      Secant.Direction (fun y => ∫ ω, f y ω ∂μ) x (move z)
        ((4*(1+C)+2)*Real.exp (-c*n)) := by
  obtain ⟨z,hz,ht,hu,hd⟩ := MatrixTrial.direction (p := p.budget h) (n := n) t
    h.large p.small hf
  obtain ⟨o⟩ := ho z hz
  refine ⟨z,hz,ht,hu,o.compare ?_⟩
  have hn := zero_le_one.trans h.large
  have hh := damping hn (p.radius 0 (Nat.zero_le _)) hs hr hη hc
  have ht' := p.weak.trans (Real.rpow_le_one_of_one_le_of_nonpos h.large (by norm_num))
  have hg := (mul_le_of_le_one_right p.coupling.le
    (Real.rpow_le_one_of_one_le_of_nonpos h.large (by norm_num : (-1/50:ℝ) ≤ 0))).trans ht'
  have hp : 0 ≤ 4*(1+C) := by linarith only [h.constant]
  have hw := (p.positive p.J le_rfl).le
  have he : (t.series 1 z).D p.J ≤ 4*(1+C)*p.W p.J :=
    hd.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hg) hw)
  refine (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ η⁻¹^2 * (p.s p.J)⁻¹^6)).trans ?_
  exact le_trans (le_of_eq (by unfold W; ring)) (mul_le_mul_of_nonneg_left hh hp)

end Critical.Tangent
