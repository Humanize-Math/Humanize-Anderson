import Critical.ClockThermalCenter
import Critical.PivotResolved
import Critical.MeterHalfRay
import Critical.TransitTangentSites

/-! Continuation beyond the final shooting radius. Both estimates
below are on a single mesh with a fixed base point and velocity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotTerminalControlFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



namespace Gauge

def TailMean (s : Gauge W φ m B A) (w : Input) (v : State) (N R D : ℝ) : Prop :=
  ∀ L ∈ Icc A (2*N), ∀ z : s.Shot (-β*L), s.BeforeShot w (-β*L) (2*R) →
    ∀ h : s.Room w, h.Exclusion (s.grid.firstFace (-β*L)) (crudePrice m) →
      ∃ (U : (ℕ → Ω) → UnitTorusOperator) (u : ℝ), z.Annular w U ∧
        z.Points h (direction v) U (u*D) ∧ 0 ≤ u ∧ u ≤ Real.exp (A/32)

def TailHeat (s : Gauge W φ m B A) (w : Input) (v : State) (N R D : ℝ) : Prop :=
  ∀ z : s.Shot (-N/100), s.BeforeShot w (-N/100) (2*R) →
    ∀ h : s.Room w, h.Exclusion (s.grid.firstFace (-N/100)) (crudePrice m) →
      ∃ (U : (ℕ → Ω) → UnitTorusOperator) (u : ℝ), z.thermalMotion h U ∧
        z.Points h (direction v) U (u*D) ∧ 0 ≤ u ∧ u ≤ Real.exp (A/32)

theorem before_heat (hb : β ≤ 1/100000000) (hN : 0 < N)
    (hc : Covered W φ m B J R N) (hs : ActiveCenter W φ m B J R N n w)
    (he : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ)) :
    s.BeforeShot w (-N/100) (2*R) := by
  obtain ⟨u,⟨L,hu⟩,hf⟩ := (hs.2.and_eventually
    ((s.before_center hc hN he ha hs.2).filter_mono nhdsWithin_le_nhds)).exists
  have ht : -N/100 ≤ -β*L := by
    linarith only [mul_le_mul_of_nonneg_right hb hN.le,
      mul_le_mul_of_nonneg_left hu.short q.beta.le,hN]
  exact fun j hj t h hy => hf L hu j hj t h (hy.trans_le ht)

end Gauge

namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < g) (hq : g^2*N ≤ 64)

variable (he : |d| ≤ C)
  (hf : Matched (T.m 0) (T.b 0) C d N g a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)


local notation "z₀" => resolved h p hg hq he hf hi ht
local notation "k₀" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0

theorem view_probe (ρ : State)
    (hm : s.TailMean w (reverseVelocity (r₀) g (Tangent.Match.trial a b g (1,ρ))) N R
      (T.D (k₀) (Tangent.Match.trial a b g (1,ρ)))) :
    (z₀).ViewProbe ρ w s R := by
  intro L hL z hb hu hr
  obtain ⟨U,u,hU,hp,h₁,h₂⟩ := hm L hL z hb hr (hu hr)
  have hy : -β*L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le)
    (s.pos.le.trans hL.1)
  exact ⟨U,_,u,hU,by rw [resolved_same];exact hp,
    resolved_read h p hg hq he hf hi ht hy h₁ h₂⟩

theorem heat_probe (ρ : State) (hb : β ≤ 1/100000000) (hN : 0 < N)
    (hc : Gauge.Covered W φ m B J R N) (hs : ActiveCenter W φ m B J R N n w)
    (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ)) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hm : s.TailHeat w (reverseVelocity (r₀) g (Tangent.Match.trial a b g (1,ρ))) N R
      (T.D (k₀) (Tangent.Match.trial a b g (1,ρ)))) :
    ∀ (z : s.Shot (-N/100)) (hr : s.Room w), ∃ U i u, z.thermalMotion hr U ∧
      z.Points hr (direction ((z₀).move ρ)) U (u*((z₀).series ρ).D i) ∧
      (z₀).Read A (-N/100) i u := by
  intro z hr
  obtain ⟨U,u,hU,hp,h₁,h₂⟩ := hm z (Gauge.before_heat hb hN hc hs hn ha) hr
    (Gauge.center_exclusion hb hc hs hn ha hw hr)
  exact ⟨U,_,u,hU,by rw [resolved_same];exact hp,
    resolved_read h p hg hq he hf hi ht (by linarith only [hN]) h₁ h₂⟩

end Shooting
end Critical.Shield.Method.Vary
