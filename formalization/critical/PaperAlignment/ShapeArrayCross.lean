import PaperAlignment.ShapeArrayEdges
import PaperAlignment.ShapeArrayPair
import PaperAlignment.VaryCrossPair
import Critical.TransitArcPath

/-! Compare all fixed displacements of the registered array against a
single independently obtained moving-matrix array. -/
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

theorem array_cross
    (hi : Tendsto i atTop (Cutoff.approach u))
    (hκ : 0 < κ)
    (ht : ReadTestsAt W φ m B J b.B r κ)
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
    (hm : ∀ {γ : ℝ} {q : Plan γ} {e : Method q.setup} {R T : ℝ},
      TraceTests W φ m e B J b.B R T r κ → ∀ D > (0:ℝ),
        ∀ᶠ j in atTop, ∀ᶠ n in atTop, RegularEdge d.s.β D j (Z n) →
          DirectMeter W φ e B R T (24*κ) j (Z n)) :
    (p.installed f A z J).CrossPair φ (Seed.copy W 0) i Z := by
  let v := p.installed f A z J
  obtain ⟨γ,q,e,R,T,K,δ,L,ξ,hγ,hK,hδ,hu,hL,hξ,ha',h₀,hfast,hcost,htr⟩ := ht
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
  refine array_pair (w:=w) z.decay z.pos hκ hD hreach hread hread' hseg
    hK hδ hu hL hξ ha' h₀ hγ hfast hcost ?_ (hm htr D hD)
  have hearly : p.EarlyMeter f A z e J u R T (24*κ) := htr.early hc
  filter_upwards [hearly D hD,hb] with j hj hv
  have hlast := ((v.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop j)
  filter_upwards [hi.eventually hj,hi.eventually hv,hi.eventually hlast] with n hn hn' hl
  exact hn _ j le_rfl hl (hn' a hlo)

end Critical.Shield.Method.Vary.Batch
