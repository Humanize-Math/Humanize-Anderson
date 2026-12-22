import Critical.PivotStillControl

/-! No neighborhood estimate is required in the shooting problem.
The scale discount is supplied by the actual solution of its linear system. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotCenterBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def CenterBounds (s : Gauge W φ m B A) (w : Input) (n : ℕ)
    (J R N C θ d g : ℝ) (x : Tangent.Match.Velocity MatrixData) (D : ℝ) : Prop :=
  let v := reverseVelocity (Tangent.Radii.radius N A θ 0) g x
  |2*g*v.2.1 - d*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) →
  ‖kinetic v‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) →
  ‖direction v‖ ≤ Real.exp (8*A) → s.TailMean w v N R D ∧ s.TailHeat w v N R D ∧
  (NearSite W φ m.half B J R N n w → ∀ g : Gauge W φ m.half B A,
    (∀ᶠ u in 𝓝 w, g.Room u) → g.TailMean w v N R D) ∧ s.TailStill w v N R D

variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < g) (hq : g^2*N ≤ 64)

variable (he : |d| ≤ C)
  (hf : Matched (T.m 0) (T.b 0) C d N g a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)


local notation "z₀" => resolved h p hg hq he hf hi ht
local notation "k₀" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0



include he hf hi ht in
theorem center_end {α : ℝ} (hN : 0 < N) (hc : Gauge.StillControl W φ m B J R N C α)
    (hs : ActiveCenter W φ m B J R N n w) (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (ρ : State)
    (hh : T.matrix (k₀) (Tangent.Match.trial a b g (1,ρ)) = 0)
    (hb : CenterBounds s w n J R N C θ d g (Tangent.Match.trial a b g (1,ρ))
      (T.D (k₀) (Tangent.Match.trial a b g (1,ρ)))) :
    FinalBounds s w n J R N C θ d g (StillDirections W φ m B J R N C α)
      (Tangent.Match.trial a b g (1,ρ)) (T.D (k₀) (Tangent.Match.trial a b g (1,ρ))) := by
  intro hv hk hd
  obtain ⟨hm,hk',hp,hf'⟩ := hb hv hk hd
  refine ⟨hm,hk',hp,hc hs hn ha hw hd hf' ?_⟩
  intro Z u hz hu hu'
  have hy : -Critical.Budget.a*Z ≤ 0 := by
    unfold Critical.Budget.a
    linarith only [hN,hz.2]
  have hhit := (resolved_finish h p hg hq he hf hi ht ρ).mpr hh
  have hh' := (z₀).read_bound ρ hhit (resolved_read h p hg hq he hf hi ht hy hu hu')
  rw [neg_mul,sub_neg_eq_add] at hh'
  exact hh'

end Shooting
end Critical.Shield.Method.Vary
