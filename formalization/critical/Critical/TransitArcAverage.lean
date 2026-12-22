import Critical.TransitArcSecantCost
import Critical.TransitArcRightMoment
import Critical.TransitArcJet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return LinearFlow
namespace Shot
variable (p : s.Shot y)
variable {v : Input} {ε E : ℝ}

variable (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
local notation "α₀" => Meter.refSum t₀ 0
variable {X : ℝ} (b : s.Account X) {k : Grid 4} {F : (ℕ → Ω) → ℝ}

include b in
theorem harmonic_moment (ha : -A ≤ y) (hs : t₀ ≤ β/2) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hv : ‖v‖ ≤ Real.exp (10*A)) (hk : lowProbe k) (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ X^6) :
    RightMoment ν₀ (h.safe (s.grid.firstFace y))
      (fun t z => F z*p.harmonicSecant w v k t z)
      (fun z => F z*p.harmonicJet h v k z) (Real.exp (crudePrice m*A)) := by
  refine ⟨.of_forall fun t => (hm.mul (p.harmonicSecant_meas v k t)).aestronglyMeasurable,
    p.harmonic_secants b ha hs hw hv hk hm hf,?_⟩
  intro θ hθ
  exact (p.harmonic_safe_limit (v:=v) h k hw hθ).mono fun _ hz => tendsto_const_nhds.mul hz

def harmonicMean (v : Input) (k : Grid 4) :=
  ∫ z in h.safe (s.grid.firstFace y), p.harmonicJet h v k z ∂ν₀

def harmonicMixed (v : Input) :=
  ∫ z in h.safe (s.grid.firstFace y), p.harmonicFluctuation w z * p.harmonicJet h v 0 z ∂ν₀

include b in
theorem harmonic_average (ha : -A ≤ y) (hs : t₀ ≤ β/2) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hv : ‖v‖ ≤ Real.exp (10*A)) (hk : lowProbe k)
    (hr : (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      |(∫ z, p.harmonicSecant w v k t z ∂ν₀) - p.harmonicMean h v k| ≤ 4*Real.exp (-A) := by
  have hh := p.harmonic_moment h b ha hs hw hv hk (F:=fun _ => 1) measurable_const
    (fun _ => by rw [abs_one]; exact one_le_pow₀ b.one)
  simpa only [one_mul,harmonicMean] using hh.average (h.safe_meas p.bound) hr

end Shot
end Gauge
end Critical.Shield.Method.Vary
