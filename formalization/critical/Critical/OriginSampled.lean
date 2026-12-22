import Critical.OriginSeed
import Critical.OriginTests

/-! The actual initial polynomial and its four sets of observations.
The velocity equations use the same initial contact realization. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originSampledInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin



namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (w : Input) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (s : Gauge W φ m B A) (hw : ∀ᶠ u in 𝓝 w, s.Room u)

def Sampled (n : ℕ) (r : Rules) (R : ℝ) : Prop :=
  ∃ e : Gauge.Bounds,
    let g := w.2.1.2.1
    let d := Gauge.leading w.2.1
    let T := s.measurements p hu hw e
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    let z := h.geometry p hg hq
    s.SampleInputs p hu hw e C ∧
    ∀ a b, Matched (T.m 0) (T.b 0) C d N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum p hu hw (1,a,b,0) 0 = 0 →
      |(Tangent.Radii.radius N A θ 0)^2*Gauge.initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      s.InitialInputs p hu hw e C a b ∧ T.Iteration (z.budget h.ready) z.size a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled p hu (le_refl (Tangent.Radii.count N A θ))
        let F := P.spectrum hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x
        F 0 = 0 →
        P.varianceRow hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x = 0 →
        Tangent.Match.project F = 0 →
          EndTest s w n r N θ C d g R x (e.D (Tangent.Radii.count N A θ) x)

theorem sampled (hp : w ∈ Gauge.Plate β J A) (hv : Tangent.Origin.Window φ J C N)
    (hx : Gauge.BaseWindow φ β J N) (hy : Gauge.ModeWindow φ C N)
    (ht : Sampled h p hu w hg hq s hw n r R) :
    Expanded h p hu w hg hq s hw n r R := by
  obtain ⟨e,hl,hb⟩ := ht
  have he := s.sample_remainders p hu hw e hp hx hv hg hq hl
  refine ⟨e,he,?_⟩
  intro a b hm ha
  obtain ⟨h₁,h₂⟩ := s.matched_mass p hu hw e hp hy hv hg hq he ha hm.slope hm.mass
  obtain ⟨hi,hj⟩ := hb a b hm ha h₁ h₂
  exact ⟨s.initial_of_inputs p hu hw e h hp hy hg hq hm.slope hi,hj⟩

end Shooting

structure SampledTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ : ℝ) (r : Rules) (hu : β ≤ 1/100000000) : Prop where
  outside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ¬ActiveCenter W φ m B J R N n w →
    ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w, d ∈ (r.tests N n).good u
  inside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      ∀ hw : ∀ᶠ u in 𝓝 w, s.Room u,
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        Shooting.Sampled h p hu w hg hq s hw n r R


theorem SampledTests.expanded {hu : β ≤ 1/100000000}
    (ht : SampledTests W φ m B J R N C θ r hu) (hv : Tangent.Origin.Window φ J C N)
    (hx : Gauge.BaseWindow φ β J N) (hy' : Gauge.ModeWindow φ C N) :
    ExpandedTests W φ m B J R N C θ r hu := by
  refine ⟨ht.outside,?_⟩
  intro n ha w hw h₀ A he s hf hh hl hd hr hy h p hg hq
  exact Shooting.sampled h p hu w hg hq s hr hh hv hx hy'
    (ht.inside n ha w hw h₀ A he s hf hh hl hd hr hy h p hg hq)

end Critical.Shield.Method.Vary
