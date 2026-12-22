import Critical.TransitArcScalarThirdStart
import Critical.TransitArcScalarRows
import Critical.TransitArcScalarRings

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentArcThirdBaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open TwoLoop TwoLoop.Return TwoLoop.Return.Difference

local notation "Bloc" => Tangent.Match.Velocity MatrixData

open Cubic (Price)
open Cubic.Feed (variation Wide)

def ThirdAtBase (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N : ℝ) : Prop :=
  ∀ {M θ R u : ℝ} {g : Gauge W φ m B M} {x : State},
    MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (fr : g.FreeLevel x), Fit N M θ →
    ∀ {σ c l : ℝ} {L : MatrixData}, 0 < σ → |c| ≤ 1000*σ → |l| ≤ 800*σ → ‖L‖ ≤ 1 →
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let X : Bloc := (0,c,2*x.2.1*l,σ • L)
    let h := fr.around.self_of_nhds
    Price (radiusTime r) (σ/root N^148)
      (variation ν₀ (h.records t X (g.grid.firstFace r) r) 0 0)

theorem third_at_base (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ThirdAtBase W φ m B J N := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (alarm_windows q.beta B)
  filter_upwards [Shot.third_uniform_initial W φ m hprof B (J/2) hu (le_refl 0),
    Cubic.Feed.wide,eventually_ge_atTop A] with N h₀ hN hn M θ R u g x hi hx fr p₁
  intro σ c l L hs hc hl hL t r X h
  let p := g.scheduled p₁ hu (Nat.zero_le _)
  have hp := plate_at_base hx
  have he : h.data.g = x.2.1 := (values h.pos x h.inside).2.1
  have hq := (h.plate_strength hp p₁).2.1
  rw [he] at hq
  have hb : x.2.1^2*N ≤ 64 :=
    (mul_le_mul_of_nonneg_left p₁.low (sq_nonneg _)).trans ((le_div_iff₀ g.pos).mp hq)
  have hy : Real.log (Tangent.Radii.radius N M θ 0) ≤ -β*M := (first_early p₁).trans (by
    linarith only [mul_le_mul_of_nonneg_right hu g.pos.le,g.pos])
  have hw := hA M (hn.trans p₁.low)
  have ha := active_at_base hi hx h hw.1 hw.2 p.bound
  have hh : (ν₀).real (h.safe (g.grid.firstFace (Real.log (Tangent.Radii.radius N M θ 0))))ᶜ ≤
      Real.exp (-100*M) := by
    refine (fr.rare p hy h).trans (Real.exp_le_exp.mpr ?_)
    have hc' : 100 ≤ crudePrice m + 2 := by
      linarith only [crudePrice_history m,historyExponent_nonneg m]
    linarith only [mul_le_mul_of_nonneg_right hc' g.pos.le]
  have hi₀ := h₀ fr.around p₁ hp ha hh 0 0 (by simp) (by simp;positivity)
  have he₀ := (p.channels_good h t fr.around)
  have hg := h.data.g_positive.trans_eq he
  have hpos := zero_lt_one.trans_le hN.1
  have hh₀ := hi₀.direction he₀ (by change 0 ≤ N^(1/2000:ℝ)*x.2.1^3;positivity) hs hc hl hL
  have ht : radiusTime r = t^2 := by
    unfold r radiusTime
    rw [Real.exp_log (p₁.pos (Nat.zero_le _))]
  rw [ht,p.records_eq h t X]
  exact hh₀.weaken (hN.third_start hg (by linarith only [hb]) hs)

end Gauge
end Critical.Shield.Method.Vary
