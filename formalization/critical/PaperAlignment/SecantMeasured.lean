import PaperAlignment.SecantEqual
import PaperAlignment.SecantAccount
import PaperAlignment.SecantPrepared

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def MeasuredSecant (v : Gauge W φ m B L) (J R T N ε : ℝ) : Prop :=
  v.SecantAt J R T N ε ∧
  (∀ b p z : State, p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
    z.2 = p.2 → v.secantError N p z b ≤ Real.exp (-(1/400)*N)) ∧
  ∀ C K δ D₀ ξ, Meter.Control D₀ C → 2*ξ+δ ≤ ε → 1 ≤ K → 0 < δ →
    ∀ b p z : State, p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
    v.ChordCosts J R T p z b N K δ D₀ ξ →
    v.secantError N p z b ≤
      2*(lineCost C D₀ K*N^(-δ))*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) +
        Real.exp (-(1/400)*N)

def MeasuredSecants (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop,
    ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      v.MeasuredSecant J R T N ε

theorem measured_secants (d : Family m) (norms : Collar.normalized m) (hh : 103 < m.H)
    (hb : 0 < B) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B)
    (hclock : Trajectory.Chart.ClockFamily W φ m B)
    (hfirst : SecantStrips W φ m B) :
    MeasuredSecants W φ m B := by
  filter_upwards [chord_strips W φ m d norms hh hb (by linarith only [q.beta,hδ]) hu hc hc',
    hclock,hfirst] with R hR hr h₁
  filter_upwards [hR,h₁] with T ht h₂
  filter_upwards [ht,hr,h₂] with J ⟨A,hA⟩ ⟨_,rates,e,h,hg⟩ h₃
  intro ε he
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp hA
  have he' := half_pos he
  filter_upwards [power_window hu he' (site_power_uniform h hb hu d he') hg,
    h₃ ε he,chord_measure_size q.beta he,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop L₀] with N hw hf hsize hn h₀
  intro L v hl ht
  have w := hL L (h₀.trans hl) v
  have hs := hf v hl ht
  obtain ⟨ha,hb'⟩ := hsize hl
  obtain ⟨hl',hu'⟩ := v.site_shot hb hu hl ht
  have ho : v.Observation (-N/100) := ⟨hl',hu'⟩
  refine ⟨hs,fun _ _ _ hp hz => same_coupling_secant hn w.region.small hp hz hs,?_⟩
  intro C K δ D₀ ξ hC hξ hK hδ b p z hp hz hc
  have hm := hb' _ _ hp.1.small hp.2.2
  have hN : 0 < N := by linarith only [hn]
  have hw' : 0 ≤ Secant.weight N (clock z-clock p) (kinetic z-kinetic p) := by
    unfold Secant.weight
    positivity
  rcases hw'.eq_or_lt with h₄|h₄
  · have hh' := coupling_error hn w.region.small hp hz hs.1 h₄.symm
    have hg : ‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p| = 0 := by
      unfold Secant.weight at h₄
      have hh := congrArg (fun x : ℝ => N⁻¹*x) h₄.symm
      simpa only [mul_add,inv_mul_cancel_left₀ hN.ne',mul_zero,add_comm] using hh
    rwa [hg,mul_zero,zero_add]
  exact hs.2.2.2 C K δ D₀ ξ hC hξ hK hδ b p z hp hz
    (hc.jets w hw hu he hn hl ht ha ho hm hp hz h₄)

end Gauge
end Critical.Shield.Method.Vary
