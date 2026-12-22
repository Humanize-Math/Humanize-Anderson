import Critical.ClockThermalField

/-! Estimate the signed means and covariance by the same two-point cost. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalIntegrateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (g.grid.firstFace y)

open Tangent

def thermalPrice (β : ℝ) := meanPrice β * 195^2 * (Real.exp 8)^2

theorem mean_price (hb : 0 < β) : 1 ≤ meanPrice β := by
  unfold meanPrice
  linarith only [div_nonneg (sq_nonneg (195:ℝ)) hb.le]

theorem thermal_nonneg (hb : 0 < β) : 0 ≤ thermalPrice β :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (mean_price hb)) (sq_nonneg _)) (sq_nonneg _)

theorem weighted_speed (v : Input) (U : (ℕ → Ω) → Operator) {k : Grid 4}
    (ht : t₀ ≤ 1) (hk : lowProbe k) (z : ℕ → Ω) {X : ℝ} (hx : |X| ≤ meanPrice β/t₀) :
    t₀^6 * (X*p.speedMode h v (p.shiftedJet h v U) k z)^2 ≤
      p.square h v (p.shiftedJet h v U) z * (thermalPrice β/t₀)^2 := by
  let T := p.terminal h v (p.shiftedJet h v U) z
  have hh := warm_test (c₀).positive ((p.scan_time h).le.trans ht) hk T
  have hp := mul_le_mul hx (p.thermal_factor h ht hk) (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [← abs_mul] at hp
  have hh' := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp 2) hh
    (sq_nonneg _) (sq_nonneg _)
  rw [sq_abs,← mul_pow] at hh'
  rw [p.speed_eq,← mul_assoc,square,mul_assoc ((c₀).S^6)]
  refine mul_le_mul (pow_le_pow_left₀ (Mass.pos y).le (p.scan_time h).ge 6) (hh'.trans_eq ?_) (sq_nonneg _) (pow_nonneg (c₀).positive.le _)
  change _ = energy (warm_pos (c₀).positive) T * _
  unfold thermalPrice
  ring

theorem weighted_thermal {F B' : (ℕ → Ω) → ℝ} {k : Grid 4} (ht : t₀ ≤ 1)
    (hk : lowProbe k) (hf : ∀ z, |F z| ≤ meanPrice β/t₀)
    (hi : IntegrableOn (fun z => F z * p.actualMode h v k z) (E₀) ν₀)
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    {d : MotionData g U} (hc : d.Read B' (fun z => F z • p.modeFunctional h k z))
    (hd : 0 ≤ D) (ho : p.Oscillation h v U D) :
    |∫ z in (E₀), F z*p.actualMode h v k z ∂ν₀| ≤
      D*thermalPrice β/t₀^4+Real.exp (-A) := by
  have hy := Mass.pos y
  rw [show D*thermalPrice β/t₀^4 = D*(thermalPrice β/t₀)/t₀^3 by ring]
  refine signed_cancellation (h.safe_meas p.bound) hs hc.cancel.1 hc.cancel.2
    hc.integrable hc.bound hi ho.1 hy (div_nonneg (thermal_nonneg q.beta) hy.le) hd
      (.of_forall fun z => ?_) ho.2
  change _ * (F z*p.actualMode h v k z + F z*p.modeFunctional h k z (U z))^2 ≤ _
  rw [← mul_add,p.thermal_add]
  exact p.weighted_speed h v U ht hk z (hf z)

theorem thermal_physical (hw : ∀ᶠ u in 𝓝 w, g.Room u) (ht : t₀ ≤ 1)
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hc : p.thermalMotion h U) (hp : p.Points h v U D) (hd : 0 ≤ D) :
    p.Physical h v (D*thermalPrice β/t₀^4+Real.exp (-A)) := by
  obtain ⟨d,h₁,h₂⟩ := hc
  have hh := hp.oscillation hw
  constructor
  · intro k hk
    have hc : d.Read (p.observedMode k w) (fun z => (1:ℝ) • p.modeFunctional h k z) := by
      simpa only [one_smul] using h₁ k hk
    have hf (_z : ℕ → Ω) : |(1:ℝ)| ≤ meanPrice β/t₀ := by
      rw [abs_one,le_div_iff₀ (Mass.pos y),one_mul]
      exact ht.trans (mean_price q.beta)
    have hi : IntegrableOn (fun z => 1 * p.actualMode h v k z) (E₀) ν₀ := by
      simpa only [one_mul] using (p.physical_integrable h hw v k).1
    simpa only [one_mul,signedMode] using p.weighted_thermal h ht hk hf hi hs hc hd hh
  exact p.weighted_thermal h ht (Or.inl rfl) (p.center_range h ht)
    (p.physical_integrable h hw v 0).2 hs h₂ hd hh

end Shot
end Gauge
end Critical.Shield.Method.Vary
