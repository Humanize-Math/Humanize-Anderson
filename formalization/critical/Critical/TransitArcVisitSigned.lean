import Critical.TransitArcVisitHeat

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance visitSignedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent

namespace Gauge
open TwoLoop.Physical TwoLoop.Return LinearFlow
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Shot
variable (p : s.Shot y) (h : s.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (s.grid.firstFace y)
open Lens Lens.Annular LinearFlow.Meter

theorem weighted_harmonic {F B' : (ℕ → Ω) → ℝ} {k : Grid 4} (ht : t₀ ≤ 1)
    (hk : lowProbe k) (hf : ∀ z, |F z| ≤ meanPrice (β/2)/t₀)
    (hi : IntegrableOn (fun z => F z * p.harmonicJet h v k z) (E₀) ν₀)
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    {d : MotionData s U} (hc : d.Read B' (fun z => F z • p.harmonicFunctional h k z))
    (hd : 0 ≤ D) (ho : p.Oscillation h v U D) :
    |∫ z in (E₀), F z*p.harmonicJet h v k z ∂ν₀| ≤
      D*harmonicPrice β/t₀^4+Real.exp (-A) := by
  have hy := Mass.pos y
  rw [show D*harmonicPrice β/t₀^4 = D*(harmonicPrice β/t₀)/t₀^3 by ring]
  refine signed_cancellation (h.safe_meas p.bound) hs hc.cancel.1 hc.cancel.2
    hc.integrable hc.bound hi ho.1 hy (div_nonneg (harmonicPrice_nonneg q.beta) hy.le) hd
      (.of_forall fun z => ?_) ho.2
  change _ * (F z*p.harmonicJet h v k z + F z*p.harmonicFunctional h k z (U z))^2 ≤ _
  rw [← mul_add,p.harmonic_add]
  exact p.weighted_harmonic_speed h v U ht hk z (hf z)


/-- The averaged linear readings and the centered quadratic reading share the
same transporting motion. In particular the field can be centered at zero. -/
theorem harmonic_signed {X : ℝ} (b : s.Account X) (ha : -A ≤ y)
    (ht : t₀ ≤ β/2) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (10*A))
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hm : p.harmonicMotion h U) (hp : p.Points h v U D) (hd : 0 ≤ D) :
    p.HarmonicSigned h v (D*harmonicPrice β/t₀^4+Real.exp (-A)) := by
  obtain ⟨d,h₁,h₂⟩ := hm
  have hh := hp.oscillation hw
  have h₀ : t₀ ≤ 1 := p.shot_unit
  rw [← visit_time] at ht
  constructor
  · have hi := (p.harmonic_moment h b ha ht hw hv (.inl rfl)
      (p.harmonicFluctuation_meas w) (p.fluctuation_price b ha ht)).square.1
    exact p.weighted_harmonic h h₀ (Or.inl rfl) (p.iso_center_range h h₀) hi hs h₂ hd hh
  · refine ⟨0,fun k hk => ?_⟩
    rw [sub_zero]
    have hc : d.Read (p.harmonic k w) (fun z => (1:ℝ) • p.harmonicFunctional h k z) := by
      simpa only [one_smul] using h₁ k hk
    have hf (_z : ℕ → Ω) : |(1:ℝ)| ≤ meanPrice (β/2)/t₀ := by
      rw [abs_one,le_div_iff₀ (Mass.pos y),one_mul]
      exact h₀.trans (mean_price (half_pos q.beta))
    have hi := (p.harmonic_moment h b ha ht hw hv hk (F:=fun _ => 1)
      measurable_const (fun _ => by rw [abs_one]; exact one_le_pow₀ b.one)).square.1
    simpa only [one_mul,harmonicMean] using p.weighted_harmonic h h₀ hk hf hi hs hc hd hh

theorem harmonic_signed_of_transport {X : ℝ} (b : s.Account X) (ha : -A ≤ y)
    (ht : t₀ ≤ β/2) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (10*A))
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hA : transportStart (β/2) ≤ A)
    (hm : p.FixedTransport h U) (hp : p.Points h v U D) (hd : 0 ≤ D)
    {ε : ℝ} (he : D*harmonicPrice β/t₀^4+Real.exp (-A) ≤ ε) :
    p.HarmonicSigned h v ε := by
  obtain ⟨hx,c,hf⟩ := p.harmonic_signed h b ha ht hw hv hs (hm.harmonic hA ha) hp hd
  exact ⟨hx.trans he,c,fun k hk => (hf k hk).trans he⟩

end Shot


end Gauge
end Critical.Shield.Method.Vary
