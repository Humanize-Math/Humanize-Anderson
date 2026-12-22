import Critical.TransitArcVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open LinearFlow
namespace Shot
variable {p : s.Shot y}
variable {v : Input} {ε E : ℝ}

/-- Only the centered zero mode and differences of the low probe means
are tested. The common shift can depend on the secant length. -/
structure LowPass (p : s.Shot y) (w v : Input) (N E : ℝ) : Prop where
  scalar : ∀ᶠ t in 𝓝[>] (0:ℝ),
    |∫ z, p.harmonicFluctuation w z * p.harmonicSecant w v 0 t z ∂ν₀| ≤ E/(4*N)
  modes : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ b : ℝ, ∀ k, lowProbe k →
    |(∫ z, p.harmonicSecant w v k t z ∂ν₀) - b| ≤ E/4

theorem LowPass.rate (h : p.LowPass w v N E) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hn : 0 < N) (he : 0 < E) :
    Meter.LowRate ν₀ N (fun x k => p.harmonic k x) w v E := by
  intro r hr
  filter_upwards [h.modes,p.harmonic_variation hw (by positivity) h.scalar,
    self_mem_nhdsWithin] with t hb hvar ht
  have ht₀ : 0 < t := ht
  obtain ⟨b,hb⟩ := hb
  refine ⟨(mul_le_mul_of_nonneg_left hvar hn.le).trans ?_,?_⟩
  · rw [show N*(3*(E/(4*N))*t) = (3/4*E)*t by field_simp; ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [he,hr]) ht₀.le
  intro i j
  have hk (k : Grid 4) (h₁ : lowProbe k) :
      |(∫ z, p.harmonic k (w+t • v) z ∂ν₀) - (∫ z, p.harmonic k w z ∂ν₀) - b*t| ≤ r*t/4 := by
    refine (Meter.mean_velocity ht₀ (p.harmonic_lp k _) (p.harmonic_lp k _) (hb k h₁)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr.le ht₀.le) (by norm_num)
  exact Meter.cosine_centered (m:=b*t) (mul_nonneg (he.trans hr).le ht₀.le)
    (hk 0 (.inl rfl)) (hk _ (.inr ⟨i,j,.inl rfl⟩)) (hk _ (.inr ⟨i,j,.inr rfl⟩))

end Shot
end Gauge
end Critical.Shield.Method.Vary
