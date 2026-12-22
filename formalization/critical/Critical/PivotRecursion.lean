import Critical.PivotWindow

/-! The block estimates only have to be checked with a capped
prefix through the terminal radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotRecursionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


structure ShootingTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ : ℝ) (r : Rules) : Prop where
  outside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ¬ActiveCenter W φ m B J R N n w →
    ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w, d ∈ (r.tests N n).good u
  inside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      (∀ᶠ u in 𝓝 w, s.Room u) →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        Shooting.AtPoint h p hg hq s w n r R

theorem ShootingTests.centers (hc : 0 ≤ C) (hβ : β ≤ 1/100000000)
    (ht : 0 < θ) (hu : θ ≤ 1/5000) (hv : ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    (hs : ∀ᶠ N in atTop, ShootingTests W φ m B J R N C θ r) :
    ∀ᶠ N in atTop, CenterTests W φ m B J R N C r := by
  filter_upwards [hs,hv,regime hc ht hu,Tangent.Radii.fits ht (by linarith only [hu]),
    eventually_gt_atTop (0:ℝ)] with N hN hV h hp hn
  refine ⟨hN.outside,?_⟩
  intro n ha w hw h₀ s hf hh hl hd hr
  have hL := le_max_left N (n:ℝ)
  have he := hp hL (hh.1.trans hl)
  obtain ⟨hg,hq⟩ := Gauge.Plate.coupling hh hn hL
  have hy := s.active_cap hV hn hβ hf rfl h₀.2
  exact Shooting.at_point h he hg hq (hN.inside n ha w hw h₀ _ rfl s hf hh hl hd hr hy h he hg hq)

end Critical.Shield.Method.Vary
