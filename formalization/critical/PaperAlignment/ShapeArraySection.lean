import PaperAlignment.ShapeArrayCross
import PaperAlignment.ShapeArrayTrace
import PaperAlignment.VaryEndpointRouteSync
import Critical.TransitArcSectionControl

/-! The interval observation construction uses the very same recorded
states as the auxiliary method of direct measurements. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Batch
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1450000
set_option maxRecDepth 3700
set_option synthInstance.maxHeartbeats 128000
open Trajectory (Rules Chart)
open Trajectory.Chart Trajectory.Body.Link LinearFlow Gauge
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ} {p : Batch W φ m B r k}
  {f : ∀ i, Option (Launch W i b)} {A H R T D κ γ u : ℝ} {z : Transit}
  {q : Plan γ} {e : Method q.setup} {Z : ℕ → ℕ → Record.Box} {i : ℕ → Cutoff}

open MatrixStart
variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}
  {l : ℕ} {a h : ℝ}

theorem moving_array_recorded (hd : RouteDirect φ W m B b l J a h r x c Z)
    (κ : ℝ) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ F : ℝ → Trajectory.Body → Fast,
      Span W φ m B J b.B r (Critical.scale j) F (Batch.allowance κ (Critical.scale j)) →
      RecordedChange W φ m B J b.B F j (Z n) (Batch.allowance κ (Critical.scale j)) := by
  have hb : d.s.β ≤ 1 := by linarith only [s.short]
  filter_upwards [hd,scale_tendsto.eventually (narrow_eventually r s.beta hb h)]
    with j hj hnar
  filter_upwards [hj] with n ⟨w,hw,h₁,h₂,h₃,h₄,h₅⟩ F ht
  obtain ⟨hu,hv,hd⟩ := hw.route_span h₁ h₂ h₃ hnar ht
  have hm := state_inverse _ (hw.route_land h₁ (Nat.lt_of_succ_lt h₂) h₃).2.toInside h₄
  have hm' := state_inverse _ (hw.route_land (Nat.le_succ_of_le h₁) h₂ h₃).2.toInside h₅
  rw [← hm] at hu hd
  rw [← hm'] at hv hd
  have he : 0 ≤ Batch.allowance κ (Critical.scale j) := by unfold Batch.allowance; positivity
  exact ⟨hu,hv,hd.trans (by linarith only [he])⟩

theorem array_section
    (hi : Tendsto i atTop (Cutoff.approach u))
    (hκ : 0 < κ)
    (ht : SectionControl W φ m B J b.B r κ)
    (hc : p.Courses f A J H u)
    (hh : (p.installed f A z J).SinglePath u)
    (ha : p.DualReach f A z J κ)
    (hseg : ∀ᶠ j in atTop, (p.installed f A z J).EndSegments φ W d B s m J (4*(2*b.B)) j)
    (hp : ∀ U, 0 < U → p.BandRegistered f A z J u U ∧ p.JointRecord f A z J u U ∧
      (p.installed f A z J).Accurate φ W d B s m u U)
    (hz : CrossTrace u Z)
    (hy : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      let v := p.installed f A z J
      v.Started φ W d B s m ((3/2)*b.B) (v.point (j+1) (Z n (j+1))) j ∧
      v.LowError φ W d B s m (Z n) j ∧ v.WindowFacts φ W d B s m (Z n) j)
    (hd : RouteDirect φ W m B b l J a h r x c Z) :
    (p.installed f A z J).CrossPair φ (Seed.copy W 0) i Z := by
  let v := p.installed f A z J
  obtain ⟨K,δ,hK,hδ,ht⟩ := ht
  intro a
  let w (n : ℕ) := v.record (i n) ((v.plan (i n)).base+(i n).width*a)
  obtain ⟨D,hD,hw,hz'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((hh.cross_trace hi a).edges s.beta).and (hz.edges s.beta))).exists
  have hhi : 0 < |a|+1 := by positivity
  have hlo : |a| ≤ |a|+1 := by linarith
  obtain ⟨hb,hj,hac⟩ := hp _ hhi
  have hread : ∀ᶠ j in atTop, ∀ᶠ n in atTop, v.StripRead φ W d B s m b.B D (w n) j := by
    filter_upwards [hj,hac.facts hh hhi,hw] with j hj hv he
    filter_upwards [hi.eventually hj,hi.eventually hv,he] with n hn hn' hd
    exact ⟨(hn a hlo).2.1,(hn a hlo).2.2,hn' a hlo,hd⟩
  have hread' : ∀ᶠ j in atTop, ∀ᶠ n in atTop, v.StripRead φ W d B s m b.B D (Z n) j := by
    filter_upwards [hy,hz'] with j hj hv
    filter_upwards [hj,hv] with n hn hd
    exact ⟨hn.1,hn.2.1,hn.2.2,hd⟩
  have hreach : v.ArrayReach φ W d B s m J b.B κ D := ha D hD
  have hσ : 0 < v.massRate := z.decay
  have hη : 0 < v.η := z.pos
  let a₀ := v.dualAlign φ W d B s m J (4*(2*b.B))
  let b₀ := v.physicalDirections φ W d B s m (v.radialChoice d B s) a₀
  let r := v.jointRate d
  let c := min v.massRate (r/4)
  have hr' : 0 < r := v.jointRate_pos d hσ s.beta
  have hh : r ≤ d.s.β/1000 := min_le_right _ _
  have hs : 20*r ≤ 1 := by linarith only [hh,s.short]
  have hcc : 2*c < r := by linarith only [hr',show c ≤ r/4 from min_le_right _ _]
  have hC := zero_lt_one.trans_le (Seed.View.one s.half)
  have hstep := interval_step (δ := δ) (κ := 24*κ) a₀ hσ hseg hK hr' hs hC hcc
  have hinterval := array_intervals hσ hκ hreach hread hread'
  have hfin := array_steps (φ := φ) (W := Seed.copy W 0) (q := v) (b := b₀)
    hK hσ (show c ≤ v.massRate from min_le_left _ _)
  refine ⟨b₀,K,δ,v.η,24*κ,c,hK,hδ,hη,by positivity,lt_min hσ (by positivity),?_⟩
  filter_upwards [hstep,hinterval,hfin,hread,hread',ht D hD,moving_array_recorded hd κ,
    hb,eventually_ge_atTop k,scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))]
    with j hs hj hf hw hy ⟨F,hF⟩ hrec hvalid hk hN
  have hlast := ((v.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop j)
  filter_upwards [hj,hw,hy,hrec,hi.eventually hvalid,hi.eventually hlast,
    hi.eventually hc,hi.eventually (Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)))]
    with n hn hn₁ hn₂ hz' hv hl hrun hlen
  change j < (i n).last at hl
  have hfix := p.recorded_change f A z hlen hk hl (hrun _ _) hF.travel (hv a hlo)
  obtain ⟨h₁,h₂⟩ := hn₁.ends hn₂
  exact hf (hs hn₁.facts hn₂.facts (hF.compare hN hK le_rfl hfix (hz' F hF.travel) h₁ h₂) hn)

end Critical.Shield.Method.Vary.Batch
