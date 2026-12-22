import Critical.TransitWideNear
import Critical.TransitWideRules
import Critical.TransitEndBound

/-! A continuation estimate on the whole current slot applies to
both clocks. All directions still come from the same solved pivot. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideControlFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




theorem NearSite.wide (h : NearSite W φ m B J R N n w) :
    NearSite W φ m B J R (max N (n:ℝ)) n w := by
  refine h.mono ?_
  rintro u ⟨L,hs⟩
  exact ⟨L,hs.range,max_le hs.bottom (by linarith only [hs.range.1.2]),hs.top,
    hs.short.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)),hs.close,hs.gauge⟩

def WideControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C V : ℝ) : Prop :=
  ∀ (z : Pivot C N) (ρ : State), z.hit ρ → ∀ {n : ℕ} {w : Input} {A : ℝ},
    N < (n:ℝ)+1 → A = max N (n:ℝ) →
    (NearSite W φ m B J R A n w → ∀ s : Gauge W φ m B A,
      (∀ᶠ u in 𝓝 w, s.Room u) → z.WideProbe ρ w s R) →
    ∀ᶠ u in 𝓝[stateBox n] w, WideDirections W φ m B J R N V n u (z.move ρ)

theorem wide_control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R C : ℝ)
    (hu : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hC : 0 ≤ C) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hj : 0 < J)
    (hcov : ∀ᶠ M in atTop, Gauge.Covered W φ m B J R M)
    (r : Rules) (hr : r.c ≤ 1/16) (hk : 184*(1+C)*64 ≤ r.K) :
    ∀ᶠ N in atTop, WideControl W φ m B J R N C (cost r N) := by
  filter_upwards [Pivot.wide_near W φ m J R hu hc hC hg hj hcov] with N h
  intro z ρ he n w A hl hA h'
  subst A
  filter_upwards [h hr hk z ρ he hl h'] with u hw
  intro L A g hi ha hz _ _ hs
  exact hw g hi ha hz hs

namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < g) (hq : g^2*N ≤ 64)

variable (he : |d| ≤ C)
  (hf : Matched (T.m 0) (T.b 0) C d N g a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)


local notation "z₀" => resolved h p hg hq he hf hi ht
local notation "k₀" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0

theorem wide_probe (ρ : State)
    (hm : s.TailMean w (reverseVelocity (r₀) g (Tangent.Match.trial a b g (1,ρ))) A R
      (T.D (k₀) (Tangent.Match.trial a b g (1,ρ)))) :
    (z₀).WideProbe ρ w s R := by
  intro L hL z hb hu hr
  obtain ⟨U,u,hU,hp,h₁,h₂⟩ := hm L hL z hb hr (hu hr)
  have hy : -β*L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le)
    (s.pos.le.trans hL.1)
  exact ⟨U,_,u,hU,by rw [resolved_same];exact hp,
    resolved_read h p hg hq he hf hi ht hy h₁ h₂⟩

end Shooting
end Critical.Shield.Method.Vary
