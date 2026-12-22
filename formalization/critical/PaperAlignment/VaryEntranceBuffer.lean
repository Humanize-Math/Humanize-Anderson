import PaperAlignment.VaryEntranceRelease

/-! The two launch faces keep a whole ball of bare masses available.
In particular the interval contains every bounded normalized displacement
from the chosen shooting base once the terminal index is sufficiently large. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEntranceBufferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {T D' : ℝ} {e : TailRange} {rates : Contact.Rates}
  {ι : Type*} {l : Filter ι} {u : ℝ} {x : ι → VaryEndpoint.Frame}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem launch_buffer (data : Tilt.Data W φ m 2 B J T rates e D')
    (hj : b.M < J) (ht : 5*b.B < T) (ha : T ≤ A)
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ n in l, ∀ {k} (p : Walk W m B (x n) b k),
      p.Control J A H r →
      ∀ z, |(p.plan A).base - z| ≤ Real.sqrt (β/2) →
      z ∈ Ioo (b.ends (x n).i).1 (b.ends (x n).i).2 ∧ |p.start.F z| ≤ b.B := by
  filter_upwards [VaryEndpoint.Micro.window_faces (Seed.copy W 0) b hw,
    release_matrix data hj ht ha hw] with n hn hr
  intro k p h z hz
  let c := (p.plan A).base
  let t := p.start
  have hc : c ∈ points (b.ends (x n).i) := h.ready.1.1
  have hs : |t.F c| ≤ 17/20*b.B := h.strict_previous (n:=0) (by have := h.last; omega)
  have he := hr t h.measured c hc hs
  obtain ⟨hl,hu⟩ := hn (Readout.reference (x n).initial)
  have ho := b.ordered (x n).i
  have h₁ := t.face (s := 1) (c := (b.ends (x n).i).1) (left_mem_Icc.mpr ho) (by rw [one_mul]; exact hl)
  have h₂ := t.face (s := -1) (c := (b.ends (x n).i).2) (right_mem_Icc.mpr ho)
    (by rw [neg_one_mul]; exact hu)
  change |c-z| ≤ _ at hz
  have hleft : (b.ends (x n).i).1 < z := by
    by_contra! hle
    have hh := he _ (left_mem_Icc.mpr ho) (abs_le.mpr
      ⟨by linarith only [hc.1,Real.sqrt_nonneg (β/2)],by linarith only [hle,(abs_le.mp hz).2]⟩)
    linarith only [h₁.sign abs_one b.pos.1,b.pos.1,(abs_le.mp hh).2]
  have hright : z < (b.ends (x n).i).2 := by
    by_contra! hle
    have hh := he _ (right_mem_Icc.mpr ho) (abs_le.mpr
      ⟨by linarith only [hle,(abs_le.mp hz).1],by linarith only [hc.2,Real.sqrt_nonneg (β/2)]⟩)
    linarith only [h₂.sign (by norm_num) b.pos.1,b.pos.1,(abs_le.mp hh).1]
  exact ⟨⟨hleft,hright⟩,he z ⟨hleft.le,hright.le⟩ hz⟩

theorem displaced_start (data : Tilt.Data W φ m 2 B J T rates e D')
    (hj : b.M < J) (ht : 5*b.B < T) (ha : T ≤ A)
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) (U : ℝ) :
    ∀ᶠ n in l, ∀ {k} (p : Walk W m B (x n) b k),
      p.Control J A H r →
      ∀ a : ℝ, |a| ≤ U → let z := (p.plan A).base+(x n).i.width*a
      z ∈ points (b.ends (x n).i) ∧ |p.start.F z| ≤ b.B := by
  have hwidth := ((Cutoff.width_tendsto.comp hw.normalized).mul_const U)
  rw [zero_mul] at hwidth
  filter_upwards [launch_buffer (H:=H) (r:=r) data hj ht ha hw,
    hwidth.eventually (ge_mem_nhds (Real.sqrt_pos.mpr (half_pos q.beta)))] with n hn hi
  intro k p h a hu
  have ht' : (x n).i.width * U ≤ Real.sqrt (β/2) := by
    simpa only [Function.comp_apply,Cutoff.width,VaryEndpoint.normalize_length] using hi
  obtain ⟨hz,hv⟩ := hn p h ((p.plan A).base+(x n).i.width*a) (by
    rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos (x n).i.width_pos]
    exact (mul_le_mul_of_nonneg_left hu (x n).i.width_pos.le).trans ht')
  exact ⟨⟨hz.1.le,hz.2.le⟩,hv⟩

end Critical.Shield.Method.Vary.MatrixStart
