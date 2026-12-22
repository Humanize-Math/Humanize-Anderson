import PaperAlignment.TargetMass

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetUniqueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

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


variable {u : ℝ} {a : Course (Space Ω) m} {x : State}

theorem ChordStrip.target_mass (h : v.ChordStrip J R A T) (ha : 5*R ≤ A)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z) (hu : |u| < R) :
    ∃ c : ℝ → ℝ, v.TargetTrack J R T u p z c ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        let f := fun y => Chord.atMass p z (t,y)
        v.lastHeight (f (c t)) = (f (c t)).2.1^2 * u ∧
        ∀ y : ℝ, Inside L (f y) → MeanPath.Interior (v.sample (f y)) P R u → y = c t := by
  have he := Chord.safe_ends hx hz v.pos
  obtain ⟨κ,C,hd⟩ := h.motion he
  obtain ⟨c,hc,ht⟩ := h.region.chord_level he hd hu
  refine ⟨c,hc,?_⟩
  intro t hh f
  obtain ⟨_,hs,hi⟩ := hc.2 t hh
  refine ⟨(v.last_eq hs.toInside).trans (congrArg (fun r => (f (c t)).2.1^2 * r) hi.actual.symm),?_⟩
  intro y hy he
  have hm : y ∈ Ioo (low L T) (high L T) := h.region.target_interval hy hs.small he
  exact (ht t hh).2 y (Ioo_subset_Icc_self hm) (target_reading he hu ha)

theorem target_strips (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m)
    (norms : Collar.normalized m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ 2*β)
    (hu : β ≤ 1/100000000)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B) :
    ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop, ∃ A : ℝ, 5*R ≤ A ∧
      ∀ᶠ L in atTop, ∀ v : Gauge W φ m B L, v.ChordStrip J R A T := by
  filter_upwards [response W φ m d norms hh hb hδ hu
    FixedMass.talenti_sharp_sobolev_four hc hc',eventually_gt_atTop (0:ℝ)] with R hR hr
  filter_upwards [eventually_gt_atTop (massPrice φ B R*(2*Real.pi)^2)] with T ht
  filter_upwards [hR,eventually_gt_atTop T] with J ⟨A,h₀,hA⟩ hJ
  refine ⟨A,h₀,?_⟩
  have he := Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))
  filter_upwards [hA,he,eventually_ge_atTop (65536:ℝ),eventually_ge_atTop T] with L hl he hn hT
  intro v
  obtain ⟨hw,h₁⟩ := Chord.large_window hn hT
  have hp : 0 ≤ massPrice φ B R := by unfold massPrice massLimit; positivity
  have w : v.Region J R A (Chord.allowance L) T :=
    ⟨(hl v).1,hw,hp,ht,hJ,by linarith only [hu],he⟩
  exact ⟨w,h₁,fun a => w.chord_motion a norms (w.chord_filtered a h₀ (hl v).2)⟩

end Gauge
end Critical.Shield.Method.Vary
