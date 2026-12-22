import PaperAlignment.VaryEndpointEntrance

/-! Initial mass selection on the full shrinking terminal cube, with
the actual cap, clipping convention and radial experiment. -/
noncomputable section
namespace Critical.VaryEndpoint.Frame
def initial (p : Frame) : Record.Point p.i.length 2 :=
  p.atMass 0 2 (by norm_num)
end Critical.VaryEndpoint.Frame

namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointLaunchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))



namespace Vary.MatrixStart
open MeanPath Shooting


variable {ι : Type*} {l : Filter ι} {u : ℝ} {d : ι → VaryEndpoint.Frame}

theorem Sweep.face {b : MassBox φ} {p : Record.Point N L} (t : Sweep W p b)
    {c s : ℝ} (hc : c ∈ points (b.ends p.i))
    (hf : 100*b.B ≤ s*VaryEndpoint.Micro.reading (Seed.copy W 0) b p.i
      (green (Readout.reference p) (b.time p.i)) c) :
    Cap.Face b.B s (t.F c) := by
  let v := t.sweep
  let r := (v.radial c hc v.first v.start.1 (v.start.2 (v.stops c hc))).some
  have he : v.a (c,v.first) / v.q c = VaryEndpoint.Micro.reading (Seed.copy W 0) b p.i
      (green (Readout.reference p) (b.time p.i)) c := by
    rw [t.entrance c hc,t.variance c hc,mul_div_cancel_left₀ _ p.i.variance_pos.ne']
  have hr := r.run
  rw [he] at hr
  exact ⟨_,_,_,_,_,hf,hr,r.cost.trans (by linarith only [b.pos.1]),v.output c hc⟩

theorem crossing (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (b : MassBox φ) (hw : VaryEndpoint.Window l u (fun n => (d n).i) (fun n => (d n).G)) :
    ∀ᶠ n in l, ∀ t : Sweep W (d n).initial b,
      Crossing b.B t.F (b.ends (d n).i) := by
  filter_upwards [VaryEndpoint.Micro.window_faces (Seed.copy W 0) b hw] with n hn t
  obtain ⟨hl,hr⟩ := hn (Readout.reference (d n).initial)
  have ho := b.ordered (d n).i
  have h₁ := t.face (s := 1) (c := (b.ends (d n).i).1) (left_mem_Icc.mpr ho) (by rw [one_mul]; exact hl)
  have h₂ := t.face (s := -1) (c := (b.ends (d n).i).2) (right_mem_Icc.mpr ho)
    (by rw [neg_one_mul]; exact hr)
  exact ⟨ho,(t.sweep.prefixes b.pos.1).continuous b.pos.1,
    by linarith only [h₁.sign abs_one b.pos.1,b.pos.1],
    by linarith only [h₂.sign (by norm_num) b.pos.1,b.pos.1]⟩

theorem starting (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hw : VaryEndpoint.Window l u (fun n => (d n).i) (fun n => (d n).G)) :
    ∀ᶠ B in atTop, ∀ (q : Plan β),
      ∀ᶠ n in l, Start φ (Seed.copy W 0) q.setup (2+1) B (d n).i.length (d n).i := by
  obtain ⟨B₀,_,h⟩ := start_large (β := β) φ (Seed.copy W 0)
  filter_upwards [eventually_ge_atTop B₀] with B hB
  intro q
  obtain ⟨T,ht⟩ := h B hB q.setup (2+1) (by norm_num)
  filter_upwards [hw.length.eventually (eventually_ge_atTop T)] with n hn
  exact ht _ hn (d n).i le_rfl (by linarith only [(d n).i.length_pos]) (d n).band.strength

theorem physical_launch (hw : VaryEndpoint.Window l u (fun n => (d n).i) (fun n => (d n).G))
    (hd : β ≤ 10*q.δ)
    (hs : ∀ᶠ n in l, Start φ (Seed.copy W 0) q.setup (2+1) B (d n).i.length (d n).i)
    (hb : 0 < B) (family : Family m) (hh : 103 < m.H)
    (hk : 1 ≤ K) (hk' : 8*(10*q.setup.δ)*K < 1/100)
    (hT : TalentiSharpSobolev4) (h : PeelControl W φ q m 2 B J rates e)
    (hmean : PrefixMode W φ q m 2 B J K rates)
    (b : MassBox φ) (hclip : b.clip = B) (htime : ∀ i, b.time i = micro (2+1) B i)
    (hJ : b.M < J) (hR : 100*(radialPrice m P rates+1) < b.B)
    (hA : 4*b.B ≤ rates.height φ β J) :
    ∀ᶠ n in l, ∃ t : Sweep W (d n).initial b, t.Measured m B J (rates.height φ β J) ∧
      Crossing b.B t.F (b.ends (d n).i) := by
  have hr := radial_bound (by norm_num) hb family hh hk hk' hT h hmean
  have hβ := q.setup.beta
  have he := ((VaryEndpoint.Window.clock_ratio hw).sub_const 1).abs
  rw [sub_self,abs_zero] at he
  filter_upwards [hs,VaryEndpoint.Window.width hw b,VaryEndpoint.Window.root_box hw,
    hw.small (by norm_num : (0:ℝ) < 1/16),he.eventually (ge_mem_nhds (by positivity : 0 < 2*β/1000)),
    hw.length.eventually (fits q.setup m.width.B),hw.length.eventually hr,crossing W b hw]
      with n hi hu hg hp hx ht hv hc
  obtain ⟨r⟩ := hi.grid_exists
  obtain ⟨t,hm⟩ := launch W φ q m (d n).initial r hi (ht _ le_rfl)
    (recorded_principal _ hp) hd b hclip (htime _) hg hx hu hJ hA
    (fun a ha hrec => hv a ha hrec _ hR)
  exact ⟨t,hm,hc t⟩

end Vary.MatrixStart
end Critical.Shield.Method
