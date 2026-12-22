import Critical.TransitEndCaps
import Critical.TransitEndCompare
import Critical.TransitEndObserve

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndResolveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open MeanPath


variable {u ρ K : ℝ} {a e : TailRange} {rates : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

/-- Fixed observations for the installed chart. The survey is reused on the
two equal clipping ranges. Continuation uses the actual return lines. -/
theorem direct_resolve (h : p.FinalTests f A z rates u J)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hmnt : ∀ v, p.Mounted v u J A f)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1) (hj : b.M ≤ J) (h₁ : 1 ≤ J)
    (hT : TalentiSharpSobolev4) (hp : 63 ≤ d.power) (hs : ρ ≤ α)
    (hB : Chart.FixedRange φ W d 2 B) (ha : m.ReadyBasis φ (2+1) B)
    (hK : 1 ≤ K) (hk' : 8*(10*s.setup.δ)*K < 1/100)
    (hta : PeelControl W φ s m 2 B (Outer.threshold φ + 1) rates a)
    (hm : PrefixMode W φ s m 2 B (Outer.threshold φ + 1) K rates)
    (g : Alarm.Family m) (hh : 103 < m.H)
    (hδ : s.δ ≤ d.s.β) (hu : d.s.β ≤ 1/100000000)
    (hc : Alarm.OffBall.Clipping W φ 64 B)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hscarce : Spatial.ScarceAt W φ m 2 B J A) (hA : 4*(2*b.B) ≤ A)
    (hr : 0 < α) (hs' : 20*α ≤ 1) :
    ∃ w : (p.installed f A z J).guarded.FixedObservations φ W u ρ, w.d.s.β = d.s.β := by
  let v := p.installed f A z J
  let mesh := v.radialChoice d B s
  let align := v.align φ W d B s m
  have hb := hB.positive
  obtain ⟨_,hstart,hprof,⟨σ,hσ,hsteps⟩,C,hC,hret⟩ := h
  have hsingle : v.SinglePath u := hprof.single
  have hcont := v.direct_continuation φ W d B s m hr hs' z.decay z.pos hist
    (fun U hU => (hsteps U hU).2.1)
    (fun _ hU => p.installed_exact f A z hb hU hmnt hsingle)
  have hguard := v.guarded.direct_continuation φ W d B s m hr hs' z.decay z.pos hist
    (fun U hU => (hsteps U hU).2.1.guarded hsingle hU)
    (fun _ hU => p.installed_exact f A z hb hU hmnt hsingle)
  have hR : 0 < (3/2)*b.B := mul_pos (by norm_num) b.pos.1
  have hw : 4*((3/2)*b.B) < 4*(2*b.B) := by linarith only [b.pos.1]
  have hsample : ∀ U, 0 < U →
      v.guarded.Sampled φ W u s m B U (Half.Domain W φ m 2 B J (4*(2*b.B))) := by
    intro U hU
    have cap := p.direct_caps f A z data h₁ hR hJ hw hB.seeds hU hf hist hsingle hcont
      hstart (hsteps U hU).1
    have samples := cap.half (by change (0:ℝ) < 2; norm_num) hU hj hist hB.seeds hsingle
    refine ⟨samples.terminal,?_⟩
    filter_upwards [samples.recorded] with j hj
    filter_upwards [hj] with i hi a h k hk
    dsimp only
    intro hv
    exact hi a h k hk hv.1
  have halarms := v.guarded.direct_alarms φ W d B s m ha data.bounds hsample
  have hshort := v.guarded.direct_spatial φ W d B s m mesh data hb g hscarce hA hsample
  have hexp := v.guarded.direct_expansion φ W d B s m mesh g hguard hsingle.guarded halarms
    hshort (hB.available s m ha)
  have hjoint := v.guarded.direct_joint φ W d B s m mesh align data.bounds hb hsingle.guarded
    g hh hδ hu hT ha.normalized hc hc' hσ (fun U hU => (hsteps U hU).2.2)
  have hback := (hret.backward hb hC hmnt hsingle).returns
  obtain ⟨t,a',ht'⟩ := hta.survey (by norm_num) hb g hh hK hk' hm
  have hC' : 0 < C := by linarith only [hC]
  have he := ((hback.local_scans ht' ht').scans.leaves hT hC' hr hs' z.pos).exits hT
  have hcontact := he.contacts hB.exits hC' data.close g.moving ha ha
  exact ⟨⟨d,hp,hguard,hcontact,hs,B,hB,
    ⟨s,m,halarms,hjoint.approx hb⟩,hjoint.twoPaths,hexp⟩,rfl⟩

end Batch
end Critical.Shield.Method.Vary

