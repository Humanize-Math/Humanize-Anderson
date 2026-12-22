import PaperAlignment.SingleSampled

/-! Part II, §19. Record the cap estimates on the very same chart
where contact identification and the comparison paths are run. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleControlResolveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem controlled_resolve (h : p.ReadFinal f A z rates u J)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hmnt : ∀ v, p.Mounted v u J A f)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1) (hj : b.M ≤ J) (h₁ : 1 ≤ J)
    (hT : TalentiSharpSobolev4) (hp : 63 ≤ d.power) (hs : ρ ≤ α)
    (hB : Chart.FixedRange φ W d 2 B) (ha : m.ReadyBasis φ (2+1) B)
    (hK : 1 ≤ K) (hk' : 8*(10*s.setup.δ)*K < 1/100)
    (hscan : Chart.ExitRange φ W (d.s.β/2/2) B)
    (hta : PeelControl W φ s.half.half m.half.half 2 B (Outer.threshold φ + 1) rates a)
    (hm : PrefixMode W φ s.half.half m.half.half 2 B (Outer.threshold φ + 1) K rates)
    (g : Alarm.Family m) (hh : 103 < m.H)
    (hδ : s.δ ≤ d.s.β) (hu : d.s.β ≤ 1/100000000)
    (hc : Alarm.OffBall.Clipping W φ 64 B)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hscarce : Spatial.ScarceAt W φ m 2 B J A) (hA : 4*(2*b.B) ≤ A)
    (hr : 0 < α) (hs' : 20*α ≤ 1) :
    ∃ w : (p.registered f A z J).guarded.FixedObservations φ W u ρ, w.d = d ∧ w.Controlled := by
  let v := p.installed f A z J
  let q := p.registered f A z J
  let mesh := v.radialChoice d B s
  let align := v.align φ W d B s m
  have hb := hB.positive
  obtain ⟨_,hstart,hprof,⟨σ,hσ,hsteps⟩,C,hC,hret⟩ := h
  have hsingle : v.SinglePath u := hprof
  have hcont := v.direct_continuation φ W d B s m hr hs' z.decay z.pos hist
    (fun U hU => (hsteps U hU).2.1)
    (fun _ hU => p.installed_exact f A z hb hU hmnt hsingle)
  have hreg : q.SinglePath u := by
    intro U hU
    obtain ⟨K,δ,c,h₁,h₂,h₃,h₄,hh⟩ := hsingle U hU
    refine ⟨K,δ,c,h₁,h₂,h₃,h₄,?_⟩
    filter_upwards [hh] with j hj
    filter_upwards [hj] with i hi a ha
    intro x l hl hv
    obtain ⟨p',r,b',hp',hr',hu',hv',ht,hg,hw⟩ := hi a ha l hl hv
    exact ⟨p',r,b',⟨hp'.length,hp'.coefficient,hp'.variance⟩,
      ⟨hr'.length,hr'.coefficient,hr'.variance⟩,hu',hv',ht,hg,hw⟩
  have hguard := q.guarded.direct_continuation φ W d B s m hr hs' z.decay z.pos hist
    (fun U hU => (hsteps U hU).2.2.1.guarded hreg hU)
    (fun _ hU => p.installed_exact f A z hb hU hmnt hsingle)
  have hR : 0 < (3/2)*b.B := mul_pos (by norm_num) b.pos.1
  have hw : 4*((3/2)*b.B) < 4*(2*b.B) := by linarith only [b.pos.1]
  have hsample : ∀ U, 0 < U →
      q.guarded.Sampled φ W u s m B U (Half.Domain W φ m 2 B J (4*(2*b.B))) := by
    intro U hU
    have cap := p.direct_caps f A z data h₁ hR hJ hw hB.seeds hU hf hist hsingle hcont
      hstart (hsteps U hU).1
    have samples := cap.half (by change (0:ℝ) < 2; norm_num) hU hj hist hB.seeds hsingle
    refine ⟨samples.terminal,?_⟩
    filter_upwards [samples.recorded] with j hj
    filter_upwards [hj] with i hi a h k hk
    dsimp only
    intro hv
    exact hi a h k hk hv.1.1
  have halarms := q.guarded.direct_alarms φ W d B s m ha data.bounds hsample
  have hshort := q.guarded.direct_spatial φ W d B s m mesh data hb g hscarce hA hsample
  have hexp := q.guarded.direct_expansion φ W d B s m mesh g hguard hreg.guarded halarms
    hshort (hB.available s m ha)
  have joint : ∃ a₀, q.guarded.JointPaths φ (Seed.copy W 0) u
      (q.guarded.physicalDirections φ W d B s m mesh a₀) := by
    by_cases hold : ∀ U, 0 < U →
        v.OffModes φ W d B s m mesh (Half.Domain W φ m 2 B J (4*(2*b.B))) align u U σ
    · exact ⟨align,q.guarded.direct_joint φ W d B s m mesh align data.bounds hb hreg.guarded
        g hh hδ hu hT ha.normalized hc hc' hσ hold⟩
    exact ⟨v.dualAlign φ W d B s m J (4*(2*b.B)),hreg.guarded,σ,hσ,fun U hU => ((hsteps U hU).2.2.2.resolve_left hold) hsingle⟩
  obtain ⟨a₀,hjoint⟩ := joint
  have hback := (hret.backward hb hC hmnt hsingle).returns
  obtain ⟨t,a',ht'⟩ := hta.survey (by norm_num) hb g.half.half hh hK hk' hm
  have hC' : 0 < C := by linarith only [hC]
  have he := ((hback.local_scans ht' ht').scans.leaves hT hC' hr hs' z.pos).exits hT
  have hd : d.s.β/2/2 ≤ 10*s.half.half.δ := by
    change d.s.β/2/2 ≤ 10*s.δ
    linarith only [s.beta,data.close]
  have hcontact := he.contacts hscan hC' hd g.half.half.moving ha.half.half ha.half.half
  have hvar := q.guarded.sampled_variance φ W u d s m hreg.guarded halarms
    (hB.available s m ha) data hsample
  exact ⟨⟨d,hp,hguard,hcontact,hs,B,hB,
    ⟨s,m,halarms,hjoint.approx hb⟩,hjoint.twoPaths,hexp⟩,rfl,s,m,halarms,hvar,⟨g⟩,data.close,hδ,hh,rfl,J,4*(2*b.B),⟨rates,e,_,data⟩,hsample⟩

end Batch
end Critical.Shield.Method.Vary
