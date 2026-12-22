import PaperAlignment.VaryEndpointUniform
import Critical.TransitSweep
import Critical.TransitInset

/-! A uniform open interval of fixed physical radius at the initial sweep.
The mass displacement may have either sign. No bound on a later
shooting value at a displaced mass is used here. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEntranceReleaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


theorem Walk.Control.strict_previous {p : Walk W m B f b k} (h : p.Control J A H r)
    (hn : n < f.i.last+1-k) :
    |(p.plan A).F n (p.plan A).base| ≤ 17/20*b.B := by
  obtain ⟨v,hl,hr⟩ := h.resume hn (h.strips.admissible n hn.le)
  have he := h.inside hn.le
  exact (v.bridge b.pos.1 he hl (hr _ he).some).inset b.pos.1 (h.ready.1.2 _ hn)

variable {T D' : ℝ} {e : TailRange} {rates : Contact.Rates}
  {ι : Type*} {l : Filter ι} {u : ℝ} {x : ι → VaryEndpoint.Frame}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem release_matrix (data : Tilt.Data W φ m 2 B J T rates e D')
    (hj : b.M < J) (ht : 5*b.B < T) (ha : T ≤ A)
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ n in l, ∀ t : Sweep W (x n).initial b, t.Measured m B J A →
      ∀ c ∈ points (b.ends (x n).i), |t.F c| ≤ 17/20*b.B →
      ∀ z ∈ points (b.ends (x n).i), |c-z| ≤ Real.sqrt (β/2) → |t.F z| ≤ b.B := by
  have hb := q.beta
  have he := ((VaryEndpoint.Window.clock_ratio hw).sub_const 1).abs
  rw [sub_self,abs_zero] at he
  filter_upwards [hw.length.eventually (data.release_at b.pos.1 ht ha),
    hw.length.eventually (fits q.setup m.width.B),hw.width b,hw.root_box,
    hw.small (by norm_num : (0:ℝ) < 1/16),
    he.eventually (ge_mem_nhds (by positivity : 0 < 2*(β/2)/1000))]
    with n hi hf hd hr hp hq
  intro t h c hc hu z hz hd'
  obtain ⟨g,hg,hg'⟩ := h
  let w := Vary.atMass (x n).initial c (hd c hc)
  have hm (a) (ha : a ∈ points (b.ends (x n).i)) : |a-1| < J*w.g^2/w.i.ε^2 :=
    box_width φ b (x n).i hj ha
  have hpr : Principal w.kinetic := recorded_principal _ hp
  have hl := hi w g hg (hf _ le_rfl) hpr hq hr (hm _ hc) _ hu
    ((hg' c hc).2.2 (hu.trans (by linarith only [b.pos.1]))) z (hd z hz) hd' (hm _ hz)
  rw [(hg' z hz).2.1]
  exact hl

end Critical.Shield.Method.Vary.MatrixStart
