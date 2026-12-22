import Critical.OriginEnergy
import Critical.OriginField

/-! First- and second-moment estimates on a common probability
space suffice for the scalar matching calculation. The high-order
variance term has already been paid for. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


open Trajectory.FirstContact.Outer MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {i j : Cutoff} {h : ℝ}
local notation "μ" => (P : Measure Ω)

open Match
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f b : Row E} {X : Ω → ℝ} {U : ℝ → ℝ → Ω → ℝ}

structure Observed (P : ProbabilityMeasure Ω) (X : Ω → ℝ) (U : ℝ → ℝ → Ω → ℝ)
    (f b : Row E) (τ : ℝ) : Prop where
  velocity : ∀ a w, Integrable (U a w) (P : Measure Ω)
  cross : ∀ a w, Integrable (fun z => X z * U a w z) (P : Measure Ω)
  mass : ∀ a w, f (1,a,w,0) = τ * ∫ z, U a w z ∂(P : Measure Ω)
  covariance : ∀ a w, b (1,a,w,0) = 2 * ∫ z, X z * U a w z ∂(P : Measure Ω)

structure MomentTests (φ : UnitTorusMollifier) (hQ : matrixCube Q (1/8))
    (X : Ω → ℝ) (U : ℝ → ℝ → Ω → ℝ) (f : Row E) (ε ℓ c g C t : ℝ) : Prop where
  inverse : |f (0,1,0,0)+1| ≤ 1/20
  first : ∀ a w, |a| ≤ 2*C*(g*ℓ^2)^2 → |w| ≤ (2+C)*(g^2)^2 →
    let F := field W φ hQ ε ℓ c g a w
    ∀ᶠ h in 𝓝[≠] (0:ℝ),
      (ε*ℓ)^2*(∫ z, ‖((h*U a w z:ℝ):ℂ)-(F h z-F 0 z)‖ ∂(P : Measure Ω)) ≤
        |h| * (t^2*(g*ℓ^2)^4)
  second : ∀ a w, |a| ≤ 2*C*(g*ℓ^2)^2 → |w| ≤ (2+C)*(g^2)^2 →
    f (1,a,w,0) = 0 →
    let Y := centeredField W φ hQ ε ℓ c g a w
    let α := g*ℓ^2
    SquareBound (P : Measure Ω) (U a w) (t*α) ∧
    SquareBound (P : Measure Ω) (fun z => (X z:ℂ)-Y 0 z) (t*α^4/16) ∧
    ∀ᶠ h in 𝓝[≠] (0:ℝ), SquareBound (P : Measure Ω)
      (fun z => deviation h (U a w z) (Y 0 z) (Y h z)) (|h| * (t*α^4/16))

variable {W}

theorem MomentTests.cubic {hQ : matrixCube Q (1/8)}
    (p : MomentTests W φ hQ X U f ε ℓ c g C t)
    (ho : Observed P X U f b ((ε*ℓ)^2)) (hp : Prices φ ε t)
    (ht : 0 < (ε*ℓ)^2) (hu : (ε*ℓ)^2 ≤ 1) (hs : Small t g ℓ)
    (hb : (contractions φ Q ε ℓ c).Bounds C t g ℓ d) :
    CubicTests W φ hQ f b ε ℓ c g C t := by
  refine ⟨p.inverse,?_,?_⟩
  · intro a w ha hw F
    filter_upwards [p.first a w ha hw] with h hh
    rw [ho.mass]
    exact scalar_compare ht.le (ho.velocity a w) (field_int W hQ ht) (field_int W hQ ht) hh
  intro a w ha hw hf V
  have ha' := zero_lt_one.trans_le hs.lower
  have hg := hs.positive
  have h₀ := zero_lt_one.trans_le hs.unit
  have hz := full_size W hp hQ ht hu hs hb ha (Terms.quadratic hb hs hw).2
  obtain ⟨hx,hy,hd⟩ := p.second a w ha hw hf
  have he : ∀ᶠ h in 𝓝 (0:ℝ), |h| ≤ (g*ℓ^2)^3/16 :=
    continuous_abs.continuousAt.eventually (ge_mem_nhds (by rw [abs_zero]; positivity))
  filter_upwards [hd,he.filter_mono nhdsWithin_le_nhds] with h hd' hh
  rw [ho.covariance]
  exact polar_compare h₀ (by positivity) hs.amplitude hh hx
    ⟨by positivity,centered_int W hQ ht,hz⟩ hy hd'
    (ho.cross a w) (centered_int W hQ ht)

end Critical.Tangent.Origin
