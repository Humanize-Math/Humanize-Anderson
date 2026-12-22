import Critical.PivotLocalControl
import Critical.OriginSlopeReady

/-! Continuation estimates are only needed for velocities solving
the measured terminal equations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotAfterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



namespace Shooting
local notation "ProbesAt" => ℕ → Input → State → Prop

def After (s : Gauge W φ m B A) (w : Input) (n : ℕ)
    (J R N : ℝ) (Y : ProbesAt) (v : State) (D : ℝ) : Prop :=
  s.TailMean w v N R D ∧ s.TailHeat w v N R D ∧
  (NearSite W φ m.half B J R N n w → ∀ g : Gauge W φ m.half B A,
    (∀ᶠ u in 𝓝 w, g.Room u) → g.TailMean w v N R D) ∧
  ∀ᶠ u in 𝓝[stateBox n] w, Y n u v

def FinalBounds (s : Gauge W φ m B A) (w : Input) (n : ℕ)
    (J R N C θ d g : ℝ) (Y : ProbesAt) (x : Tangent.Match.Velocity MatrixData) (D : ℝ) : Prop :=
  let v := reverseVelocity (Tangent.Radii.radius N A θ 0) g x
  |2*g*v.2.1 - d*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) →
  ‖kinetic v‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) →
  ‖direction v‖ ≤ Real.exp (8*A) → After s w n J R N Y v D

variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < g) (hq : g^2*N ≤ 64)

variable (he : |d| ≤ C)
  (hf : Matched (T.m 0) (T.b 0) C d N g a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)


local notation "z₀" => resolved h p hg hq he hf hi ht
local notation "k₀" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0


include he hf hi ht in
theorem finish_after {Y : ProbesAt}
    (hu : β ≤ 1/100000000) (hN : 0 < N) (hC : C ≤ N)
    (hc₀ : Gauge.Covered W φ m B J R N)
    (hl : Pivot.LocalControl W φ m B J R N C r Y)
    (hs : ActiveCenter W φ m B J R N n w) (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (ρ : State)
    (hh : T.matrix (k₀) (Tangent.Match.trial a b g (1,ρ)) = 0)
    (hb : FinalBounds s w n J R N C θ d g Y (Tangent.Match.trial a b g (1,ρ))
      (T.D (k₀) (Tangent.Match.trial a b g (1,ρ)))) :
    EndTest s w n r N θ C d g R
      (Tangent.Match.trial a b g (1,ρ)) (T.D (k₀) (Tangent.Match.trial a b g (1,ρ))) := by
  let v := reverseVelocity (r₀) g (Tangent.Match.trial a b g (1,ρ))
  intro hv hk'
  have hhit := (resolved_finish h p hg hq he hf hi ht ρ).mpr hh
  have heq : (z₀).move ρ = v := resolved_same h p hg hq he hf hi ht ρ
  have hv' := (z₀).speed_bound ρ hhit hC p.low
  rw [heq] at hv'
  obtain ⟨hm,hk₀,hp,htr⟩ := hb hv hk' hv'
  refine ⟨?_,hm⟩
  have hh₁ := heat_probe h p hg hq he hf hi ht ρ hu hN hc₀ hs hn ha hw hk₀
  have hh₂ : NearSite W φ m.half B J R N n w → ∀ s' : Gauge W φ m.half B A,
      (∀ᶠ u in 𝓝 w, s'.Room u) → (z₀).ViewProbe ρ w s' R :=
    fun h' g' hr => view_probe h p hg hq he hf hi ht ρ (hp h' g' hr)
  have hh₃ := hl (z₀) ρ hhit hs hn ha hw hh₁ hh₂ (by rwa [heq])
  rwa [heq] at hh₃

end Shooting
end Critical.Shield.Method.Vary
