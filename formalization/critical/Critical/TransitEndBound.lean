import Critical.TransitEndControl

/-! No neighborhood estimate is required in the shooting problem.
The scale discount is supplied by the actual solution of its linear system. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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




theorem Gauge.endShot (s : Gauge W φ m B A) (p : Fit N A θ) (hu : β ≤ 1/100000000) :
    s.Shot (-Critical.Budget.a*A) := by
  have hp := s.scheduled p hu (le_refl (Tangent.Radii.count N A θ))
  rw [Tangent.Radii.radius,if_neg (lt_irrefl _),Real.log_exp] at hp
  convert hp using 1
  unfold Critical.Budget.a
  ring

namespace Shooting
local notation "k₀" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0

/-- Only the annular transport of the physical inverse remains at this
terminal point. The size of its tangent is supplied by the iteration. -/
def EndRequirement {P : s.Shot (-Critical.Budget.a*A)} {H : s.Room w}
    (b : Gauge.EndBlock P H (r₀)) (n : ℕ) (J R C d : ℝ)
    (x : Tangent.Match.Velocity MatrixData) (D : ℝ) : Prop :=
  let g := w.2.1.2.1
  let v := reverseVelocity (r₀) g x
  |2*g*v.2.1 - d*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) →
  ‖kinetic v‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) →
  ‖direction v‖ ≤ Real.exp (8*A) → s.TailMean w v N R D ∧ s.TailHeat w v N R D ∧
  (NearSite W φ m.half B J R N n w → ∀ g : Gauge W φ m.half B A,
    (∀ᶠ u in 𝓝 w, g.Room u) → g.TailMean w v N R D) ∧ P.FixedTransport H (b.U x)

variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
  (he : |d| ≤ C)
  (hf : Matched (T.m 0) (T.b 0) C d N w.2.1.2.1 a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)

include he hf hi ht in
theorem center_block {α : ℝ} (hc : Gauge.EndControl W φ m B J R N C α)
    (hs : ActiveCenter W φ m B J R N n w) (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (ρ : State)
    (hh : T.matrix (k₀) (Tangent.Match.trial a b w.2.1.2.1 (1,ρ)) = 0)
    {P : s.Shot (-Critical.Budget.a*A)} (d₀ : Gauge.EndBlock P hw.self_of_nhds (r₀))
    (e : Gauge.Bounds) (heq : T.D = (d₀.close (k₀) e).D)
    (hb : EndRequirement d₀ n J R C d (Tangent.Match.trial a b w.2.1.2.1 (1,ρ))
      (T.D (k₀) (Tangent.Match.trial a b w.2.1.2.1 (1,ρ)))) :
    FinalBounds s w n J R N C θ d w.2.1.2.1 (EndDirections W φ m B J R N C α)
      (Tangent.Match.trial a b w.2.1.2.1 (1,ρ)) (T.D (k₀) (Tangent.Match.trial a b w.2.1.2.1 (1,ρ))) := by
  intro hv hk hd
  obtain ⟨hm,hk',hp,hf'⟩ := hb hv hk hd
  refine ⟨hm,hk',hp,hc (k:=k₀) (e:=e) (X:=Tangent.Match.trial a b w.2.1.2.1 (1,ρ))
    hw d₀ hs hn ha rfl hd hf' ?_⟩
  have hy : -Critical.Budget.a*A ≤ 0 := by
    unfold Critical.Budget.a
    linarith only [s.pos]
  have hhit := (resolved_finish h p hg hq he hf hi ht ρ).mpr hh
  have hh' := (resolved h p hg hq he hf hi ht).read_bound ρ hhit
    (resolved_read h p hg hq he hf hi ht hy zero_le_one
      (Real.one_le_exp_iff.mpr (by linarith only [s.pos])))
  rw [neg_mul,sub_neg_eq_add,one_mul] at hh'
  rw [← heq]
  exact hh'

end Shooting
end Critical.Shield.Method.Vary
