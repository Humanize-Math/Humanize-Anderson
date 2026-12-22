import PaperAlignment.SecantJoint
import PaperAlignment.SecantTests

import Critical.FastClampMesh

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantTestedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


open Meter.Trace.Growth
local notation "I₀" => continuum

def TestedSecants (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop, ∀ ε > (0:ℝ),
    ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ ξ > (0:ℝ), 2*ξ+δ ≤ ε →
    ∀ D₀ > (0:ℝ), ∀ᶠ K in atTop, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      ∀ b p z : State, p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
        v.ChordTests J R T p z b N K δ D₀ ξ →
        v.secantError N p z b ≤
          C * N^(-δ)*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) + Real.exp (-(1/400)*N)

theorem tested_secants (d : Family m) (norms : Collar.normalized m) (hh : 103 < m.H)
    (hb : 0 < B) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B)
    (hclock : Trajectory.Chart.ClockFamily W φ m B)
    (hfirst : MeasuredSecants W φ m B) :
    TestedSecants W φ m B := by
  filter_upwards [chord_strips W φ m d norms hh hb (by linarith only [q.beta,hδ]) hu hc hc',
    hclock,hfirst] with R hR hr h₁
  filter_upwards [hR,h₁] with T ht h₂
  filter_upwards [ht,hr,h₂] with J ⟨A,hA⟩ ⟨_,rates,e,h,hg⟩ h₃
  intro ε he δ hδ ξ hξ h₀ D₀ hD
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp hA
  obtain ⟨C,hC⟩ := Meter.control_exists hD
  obtain ⟨A₀,hA₀⟩ := Meter.Trace.nearby
  have ha : ∀ᶠ K in atTop, Ample K := by
    filter_upwards [eventually_ge_atTop (6:ℝ),eventually_ge_atTop (20*I₀),
      eventually_ge_atTop (1/(4*I₀))] with K h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  filter_upwards [ha] with K hk
  let C₀ := max 1 (2 * lineCost C D₀ K)
  refine ⟨C₀,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h₃ ε he,chord_measure_size q.beta he,
    chord_fine K A₀ hδ.1 hδ.2,arc_margins hD K hδ.1 hξ,
    eventually_ge_atTop L₀] with N hf hsize hF hM hL₀
  intro L v hl ht b p z hp hz htest
  have w := hL L (hL₀.trans hl) v
  obtain ⟨hs,hm⟩ := hsize hl
  obtain ⟨h₁,h₂⟩ := v.site_shot hb hu hl ht
  have h₄ := htest.costs w hk hA₀ hF hM (by linarith only [h₀,hξ]) hδ.1.le hl ht hs
    ⟨h₁,h₂⟩ (hm p b hp.1.small hp.2.2) hp hz
  have hN := hF.fine.positive
  refine ((hf v hl ht).2.2 C K δ D₀ ξ hC h₀ (by linarith only [hk.long])
    hδ.1 b p z hp hz h₄).trans (add_le_add ?_ le_rfl)
  rw [←mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (by positivity)

end Gauge
end Critical.Shield.Method.Vary
