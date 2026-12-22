import PaperAlignment.VaryEndpointMotion

/-! Continue through every nested mass interval and select the physical
base. In particular every recorded observation at the selected mass is
strictly interior. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointSelectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}

namespace Walk
variable {p : Walk W m B f b k} (h : p.Control J A H r)
include h

theorem Control.resume {I : Interval} (hn : n < f.i.last+1-k)
    (hi : Admissible b.B (p.plan A).F (b.ends f.i) n I) :
    ∃ v : Cap.Sweep b.B ((p.plan A).F (n+1)) (points I),
      10 ≤ v.time v.last - v.time v.first ∧
      ∀ z ∈ points I, Nonempty (Cap.Hold b.B ((p.plan A).F n z) (v.a (z,v.first)) (v.q z)) := by
  have hs (z) (hz : z ∈ points I) :=
    h.stem (Nat.le_of_lt hn) (hi.sub hz) (fun l hl => hi.earlier l hl z hz)
  have he (z) (hz : z ∈ points I) := (h.land hn (hs z hz)).2
  obtain ⟨v,hv⟩ := (p.run.gauge n hn).series (p.continuous (n+1)).continuousOn
    (D := points I) (J := J) (fun z hz => (he z hz).1)
  have hu (z) (hz : z ∈ points I) : v.course z = p.obs n z := by
    rw [p.at_step hn]
    exact hv z hz
  have hc (z) (hz : z ∈ points I) := h.retained hn (hs z hz)
  have had (z) (hz : z ∈ points I) : AdmissibleRecord W φ q m 2 B J (v.course z) := by
    rw [hu z hz]
    exact (hc z hz).1
  obtain ⟨z,hz⟩ := nonempty_Icc.mpr hi.band.ordered
  obtain ⟨hl,hr⟩ := (had z hz).times h.beta
  have ht := p.times hn z
  rw [← hu z hz] at ht
  rw [v.size z hz,v.clocks z hz,ht] at hr
  rw [v.clocks z hz,ht] at hl
  have hd := hl.trans (mul_le_mul_of_nonpos_left
    (f.i.stop_separation h.length (by omega : n ≤ f.i.last)).2 (neg_nonpos.mpr q.beta.le))
  have hg : 10 ≤ v.mesh.r v.mesh.k - (-β*f.i.stopLength n) := by
    rw [hr]
    exact f.i.stop_gap q.beta h.length h.scale h.last hn
  refine v.resume (W := W) (φ := φ) (L := 2) (B := B) (J := J) (A := A)
    b.pos.1 h.wide hd hg hi.band.safe ?_ had ?_ ?_
  · intro y hy
    rw [hu y hy]
    rfl
  · intro y hy
    rw [hu y hy]
    exact (hc y hy).2
  · intro y hy
    rw [hu y hy]
    exact (he y hy).2

theorem Control.strips : Strips b.B (p.plan A).F (b.ends f.i) (f.i.last+1-k) := by
  refine Cap.strips b.pos.1 h.first ?_
  intro n hn I hi
  obtain ⟨v,hl,hv⟩ := h.resume hn hi
  exact ⟨v.prefixes b.pos.1,fun z hz _ => v.bridge b.pos.1 hz hl (hv z hz).some⟩

theorem Control.inside (hn : n ≤ (p.plan A).k) :
    (p.plan A).base ∈ points (nested b.B (p.plan A).F (b.ends f.i) n) := by
  let v := p.plan A
  have hs : Strips v.B v.F v.I v.k := h.strips
  have hm : v.base ∈ points (nested v.B v.F v.I v.k) := by
    have hu := (hs.admissible v.k le_rfl).band.ordered
    unfold Trajectory.Plan.base baseMass
    constructor <;> linarith only [hu]
  suffices hh : ∀ l ≤ v.k, n ≤ l →
      points (nested v.B v.F v.I l) ⊆ points (nested v.B v.F v.I n) from
    hh v.k le_rfl hn hm
  intro l
  induction l with
  | zero =>
    intro _ hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact Subset.rfl
  | succ l ih =>
    intro hl hnl
    rcases Nat.eq_or_lt_of_le hnl with rfl | h'
    · exact Subset.rfl
    have hx := hs.admissible l (Nat.le_of_succ_le hl)
    rw [nested]
    exact ((hs.step l hl _ hx).reduce_spec b.pos.1).1.trans
      (ih (Nat.le_of_succ_le hl) (Nat.le_of_lt_succ h'))

theorem Control.ready : (p.plan A).Ready := by
  let v := p.plan A
  have hu : v.Safe v.base := h.strips.baseMass_spec
  refine ⟨hu,fun n hn => ?_⟩
  have he : ∃ (I : Interval) (_ : Cap.Sweep v.B (v.F n) (points I)), v.base ∈ points I := by
    cases n with
    | zero => exact ⟨v.I,p.start.sweep,hu.1⟩
    | succ l =>
      have hl := Nat.le_of_succ_le hn
      obtain ⟨w,-⟩ := h.resume hn (h.strips.admissible l hl)
      exact ⟨_,w,h.inside hl⟩
  obtain ⟨I,w,hI⟩ := he
  obtain ⟨hr,hf⟩ := w.clipped hI b.pos.1 (hu.2 n hn)
  refine ⟨I,w,hI,hr,?_,w.interior hI b.pos.1 (hu.2 n hn)⟩
  rw [← hr]
  exact hf

theorem Control.selected (hn : n < (p.plan A).k) :
    Interior (p.obs n (p.plan A).base) P b.B ((p.plan A).F (n+1) (p.plan A).base) := by
  have hu := h.ready.1
  have hs := h.stem (Nat.le_of_lt hn) hu.1 (fun j hj => hu.2 j (hj.trans (Nat.le_of_lt hn)))
  obtain ⟨ha,hb⟩ := h.retained hn hs
  exact MeanPath.retained ha b.pos.1 (by linarith only [h.wide,b.pos.1]) hb (hu.2 (n+1) hn)

end Walk
end Critical.Shield.Method.Vary.MatrixStart
