import Critical.TransitArcScalarMeasure
import Critical.TransitArcScalarMass
import Critical.TransitArcPrefixAlarm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlyScalarRowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
structure EarlyRows (N g b : ℝ) (F T : Bloc →ₗ[ℝ] ℝ) : Prop where
  positive : 0 < g
  scalar : |F (0,1,0,0)+1| ≤ 1/20
  noise : |F (0,0,2*g^2,0)| ≤ 1/root N^4
  matrix : ∀ u, |F (0,0,0,u)| ≤ 1/root N^4*‖u‖
  value : |b-g^2| ≤ 3*g*(g/1000/root N^5)
  mass : |T (0,1,0,0)| ≤ 24*g^2
  disorder : |T (0,0,g,0)-g| ≤ 7*(g/1000/root N^5)
  kinetic : ∀ u, |T (0,0,0,u)| ≤ 68*g*(g/1000/root N^5)*‖u‖

def ScalarAtBase (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N : ℝ)
    (hu : β ≤ 1/100000000) : Prop :=
  ∀ {M θ R u : ℝ} {g : Gauge W φ m B M} {x : State},
    MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (fr : g.FreeLevel x) (p₁ : Fit N M θ),
    let σ := Tangent.Radii.radius N M θ 0
    let r := g.scheduled p₁ hu (Nat.zero_le _)
    let h := fr.around.self_of_nhds
    EarlyRows N x.2.1 (∫ z, (r.centeredMode h z)^2 ∂ν₀)
      (r.massRow h fr.around σ) (r.varianceRow h fr.around σ)

theorem scalar_at_base (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ScalarAtBase W φ m B J N hu := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (alarm_windows q.beta B)
  obtain ⟨C,hwin⟩ := (Tangent.Origin.window φ).exists
  filter_upwards [scalar_columns W φ m hprof B (J/2) hu,early_mass W φ m B (J/2) hu,
    hwin (J/2),base_window φ β (J/2),eventually_ge_atTop A]
    with N hc hm hwin' hbase hn M θ R u g x hi hx fr p₁
  let h := fr.around.self_of_nhds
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
  have hl : Real.exp (-100*M) ≤ 1/100 := by
    rw [neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hw.1,Real.add_one_le_exp (100*M)])
  have hgg := h.data.g_positive.trans_eq he
  obtain ⟨h₁,h₂,h₃⟩ := hm g fr.around p₁ hp hb ha (hh.trans hl)
  obtain ⟨h₄,h₅,h₆,h₇⟩ := hc fr.around p₁ hp hbase hwin' hgg hb ha hh
  exact ⟨hgg,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end Gauge
end Critical.Shield.Method.Vary
