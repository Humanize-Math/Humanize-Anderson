import Critical.TransitArcMassTrack
import Critical.TransitArcReadyGrid
import Critical.MeterHalfCoverage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSwitchGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open TwoLoop.Return LinearFlow



open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω] {γ : ℝ}

theorem half_switches (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hd : β ≤ 10*q.δ) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hT : TalentiSharpSobolev4) (hc : OffBall.Clipping W φ 64 B)
    (hs : Trajectory.Chart.SeedRange φ (Seed.copy W 0) (β/2) 2 B) :
    4*(β/2) ≤ γ → γ ≤ 1/1000 →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, (∀ᶠ A in atTop, SwitchCovered W φ m.half B J R A) ∧
      (∀ᶠ N in atTop, SwitchTests W φ m.half B J R N γ (400/(β/2)) ((4*N)^108)) ∧
      (∀ᶠ M in atTop, MassTrack W φ m.half B J R M (γ/2)) := by
  intro hβ hγ
  obtain ⟨K,hK,hm,hk⟩ := capacity_half q.beta hu
  have hk' : 8*(10*q.half.setup.δ)*K < 1/100 := by
    have h := mul_le_mul_of_nonneg_right
      (by linarith only [hδ] : 8*(10*q.δ) ≤ 8*(10*β)) (zero_le_one.trans hK)
    change 8*(10*q.δ)*K < 1/100
    unfold Critical.Shield.Frozen.margin at hk
    linarith only [hk,h]
  have hg := gate_gauges m.half (show β/2 ≤ 10*q.half.δ by
    change β/2 ≤ 10*q.δ
    linarith only [hd,q.beta]) hs
  obtain ⟨l,hl⟩ := (uniform_closed W φ m.half 2 (by norm_num) d.half hb hT).exists
  filter_upwards [eventually_gt_atTop (100*(radialPrice m.half P (rateAt l)+1)),
    eventually_ge_atTop (40:ℝ)] with R hR hr
  filter_upwards [large_height φ (rateAt l) q.half.beta (4*R),eventually_gt_atTop (0:ℝ)] with J hJ hj
  have ha : 6*R ≤ (rateAt l).height φ (β/2) J := by linarith only [hJ,hr]
  obtain ⟨e,h,hmean⟩ := hl J
  have hi := inward (by norm_num) hb d.half hh hK hk' hT h (hmean K hm)
  have hsc := Spatial.scarcity h (by norm_num) hb d.half hc hT hh hK hk' hm
  have ha' : 12*R ≤ (rateAt l).height φ (β/2) J := by linarith only [hJ,hr]
  have hv : ∀ᶠ M in atTop, Reset.Available W φ m.half B J ((rateAt l).height φ (β/2) J) M := by
    refine Reset.ready_grid hg hsc ?_
    filter_upwards [hi] with M hi
    intro g x hx
    exact (hi _ (g.at_length x) (g.valid hx) R hR hr ha).reliable
  refine ⟨switch_covered hr ha hv,?_,mass_tracks hg hj hr ha' hsc hv
    (by linarith only [hβ,q.beta]) (by linarith only [hγ])⟩
  have hp : 0 < γ := by linarith only [hβ,q.beta]
  filter_upwards [switch_fourth hg hj hp hγ R,tests_of_fourth hr ha' hβ hsc hv] with N hf ht
  exact ht _ hf

end Gauge
end Critical.Shield.Method.Vary
