import Critical.OriginPrices
import Critical.OriginMatch

/-! Recovering the two scalar slopes by estimates on the actual
cubic observations. The derivative of the omitted square is bounded
by secants before taking the limit. -/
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

section
variable {F G : ℝ → ℝ} {D E x : ℝ}

theorem secant_close (hd : HasDerivAt F d 0)
    (hh : ∀ᶠ h in 𝓝[≠] (0:ℝ), |h*x-(F h-F 0)| ≤ |h| * D) :
    |x-d| ≤ D := by
  refine le_of_tendsto (((hasDerivAt_iff_tendsto_slope.mp hd).const_sub x).abs) ?_
  filter_upwards [hh,self_mem_nhdsWithin] with h hh hn
  have hp : h ≠ 0 := hn
  rw [slope_def_field,sub_zero]
  have he : x-(F h-F 0)/h = (h*x-(F h-F 0))/h := by field_simp;ring
  rw [he,abs_div,div_le_iff₀ (abs_pos.mpr hp),mul_comm D]
  exact hh

theorem secant_transfer (hd : HasDerivAt F d 0)
    (hv : ∀ᶠ h in 𝓝[≠] (0:ℝ), |(G h-F h)-(G 0-F 0)| ≤ |h| * (D/2))
    (hh : ∀ᶠ h in 𝓝[≠] (0:ℝ), |h*x-(G h-G 0)| ≤ |h| * (D/2)) :
    |x-d| ≤ D := by
  apply secant_close hd
  filter_upwards [hv,hh] with h hu he
  rw [show h*x-(F h-F 0) = (h*x-(G h-G 0))+((G h-F h)-(G 0-F 0)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add he hu).trans_eq (by ring))

end

open Match
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f b : Row E}

structure CubicTests (φ : UnitTorusMollifier) (hQ : matrixCube Q (1/8)) (f b : Row E)
    (ε ℓ c g C t : ℝ) : Prop where
  inverse : |f (0,1,0,0)+1| ≤ 1/20
  mass : ∀ a w, |a| ≤ 2*C*(g*ℓ^2)^2 → |w| ≤ (2+C)*(g^2)^2 →
    let F := driftSample W φ hQ ε ℓ c g a w
    ∀ᶠ h in 𝓝[≠] (0:ℝ), |h*f (1,a,w,0)-(F h-F 0)| ≤ |h| * (t^2*(g*ℓ^2)^4)
  covariance : ∀ a w, |a| ≤ 2*C*(g*ℓ^2)^2 → |w| ≤ (2+C)*(g^2)^2 →
    f (1,a,w,0) = 0 →
    let V := varianceSample W φ hQ ε ℓ c g a w
    ∀ᶠ h in 𝓝[≠] (0:ℝ), |h*b (1,a,w,0)-(V h-V 0)| ≤ |h| * (t^2*(g*ℓ^2)^5/2)

theorem CubicTests.errors {hQ : matrixCube Q (1/8)}
    (p : CubicTests W φ hQ f b ε ℓ c g C t) (hp : Prices φ ε t)
    (ht : 0 < (ε*ℓ)^2) (hu : (ε*ℓ)^2 ≤ 1)
    (hi : InitialSeries φ ε ℓ Q d H) (hs : Small t g ℓ)
    (hb : (contractions φ Q ε ℓ c).Bounds C t g ℓ d) :
    Remainders (contractions φ Q ε ℓ c) f b C t g ℓ := by
  refine ⟨p.inverse,?_,?_⟩
  · intro a w ha hw
    have hm := sample_limits W hp.2.1 hp.2.2.1 ht hu hQ hs.positive c a w
    apply secant_close (mean_derivative hi)
    filter_upwards [p.mass a w ha hw,hm.filter_mono nhdsWithin_le_nhds] with h hd he
    rw [← he.1,← hm.self_of_nhds.1]
    exact hd
  intro a w ha hw hf
  exact secant_transfer (variance_derivative hi)
    ((full_control W hp hQ ht hu hs hb.room hb.mass ha (Terms.quadratic hb hs hw).2).mono
      (fun _ hx => hx.change))
    (p.covariance a w ha hw hf)

end Critical.Tangent.Origin
