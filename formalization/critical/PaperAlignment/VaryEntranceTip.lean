import PaperAlignment.VaryEntrancePrefix
import Critical.TransitGateStage
import Critical.TransitGateInset

/-! Inspect the non-dyadic strip on the actual physical body of the frame,
including its ten independent kinetic entries. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEntranceTipFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Walk
variable {p : Walk W m B f b k}

theorem Control.deep (h : p.Control J A H r)
    (hn : n < f.i.last+1-k) :
    |(p.plan A).F n (p.plan A).base| ≤ b.B/3 := by
  obtain ⟨v,hl,hr⟩ := h.resume hn (h.strips.admissible n hn.le)
  have he := h.inside hn.le
  exact v.deep b.pos.1 he hl (hr _ he).some (h.ready.1.2 _ hn)

theorem Control.first_tip (h : p.Control J A H r)
    (hn : 0 < f.i.last+1-k) (hg : GateStage W φ m B J b.B A H (f.i.stopLength 1) r)
    {z : ℝ} (hz : z ∈ points (b.ends f.i)) (hu : |p.start.F z| ≤ b.B) :
    let w := p.run.gauge 0 hn
    Trajectory.Body.Safe β J (f.i.stopLength 1) (p.state 1 z) ∧
    (|w.stopped b.B A (p.state 1 z)| ≤ 21/50*b.B →
      GateTip W φ m B J b.B (f.i.stopLength 1) f.i.length (f.body z)
        (w.mark (p.state 1 z))) := by
  let w := p.run.gauge 0 hn
  have hd : w.Ridge J b.B A :=
    ⟨b.pos.1,by linarith only [h.wide,b.pos.1],fun _ hx =>
      h.radial _ ((f.i.stop_lower h.length h.last hn).trans_eq (w.at_length _).symm) (w.valid hx)⟩
  have hs := h.stem (n:=0) hn.le hz (by intro j hj; rw [Nat.eq_zero_of_le_zero hj]; exact hu)
  obtain ⟨ha,s,hs⟩ := hs
  have he := f.i.stop_separation h.length (Nat.zero_le _)
  have hp := w.pos
  have hw := h.tests 0 hn
  have hf := h.follows 0 hn
  obtain ⟨F,hF⟩ := hw.mean.signals hw.tube hf hw.incoming h.beta he.2 h.size h.rate hs
    (hw.pair he.1 he.2 _ hf s _ _ hs)
  have hlt : f.i.stopLength (0+1) < f.i.stopLength 0 := by linarith only [he.1,hp]
  have hv : f.i.length < 2*f.i.stopLength 1 := by
    rw [Cutoff.stopLength]
    linarith only [(f.i.dyadic h.length).2]
  have hh := hF.tests hg.tube hf hg.window.short he.2 hlt w
  have ha' := hh.arrive hg.setup hf he.1 he.2 h.clock ha hg.gain
    (mul_lt_mul_of_neg_left hlt (neg_neg_of_pos q.beta))
  obtain ⟨V,hV⟩ := hg.budget
  dsimp only
  rw [p.next hn]
  refine ⟨ha'.2.1,fun hs => hg.window.tip hg.links hg.rays hV hf hlt.le hv ?_
    (hg.works _) hd ha'.2.1 hs⟩
  intro j hj t hmem
  exact hh.gate_at hg.setup hf he.1 he.2 h.clock ha hg.gain hg.narrow hj hmem

end Walk
end Critical.Shield.Method.Vary.MatrixStart
