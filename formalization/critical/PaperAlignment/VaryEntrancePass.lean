import PaperAlignment.VaryEntranceGate

/-! Completing the actual first strip, simultaneously for all bounded
mass displacements. The base is the midpoint chosen at the *last*
shooting interval. Neither the incoming nor the outgoing mark is
a hypothesis. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEntrancePassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Batch
open Trajectory (Chart)
variable {T U : ℝ} {e : TailRange} {rates : Contact.Rates}
  {ι : Type*} {l : Filter ι} {u : ℝ} {x : ι → VaryEndpoint.Frame}
  [StandardBorelSpace Ω] [Nonempty Ω]

namespace Walk
variable {α : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}

theorem first_pass (hU : 0 < U)
    (hb : 0 < B) (norms : Collar.normalized m) (hd : d.s.β ≤ 10*s.δ)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J T rates e (|m.badRate|+12))
    (hT : 4*((3/2)*b.B) < T) (ha : T ≤ A)
    (hj : b.M < J)
    (hg : ∀ᶠ N in atTop, GateStage W φ m B J b.B A H N r)
    (hx : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ n in l, ∀ {k} (p : Walk W m B (x n) b k),
      p.Control J A H r → p.Wide U A 1 ∧ p.Inspect U A J 1 := by
  by_cases hA : 6*b.B ≤ A
  · have hw : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J b.B :=
      hg.mono fun _ h => h.works
    filter_upwards [displaced_start (H:=H) (r:=r) data hj (by linarith only [hT,b.pos.1]) ha hx U,
      first_face hs data hj hx,first_read_lip hU hb norms hs data hT hj hx,
      hx.length.eventually (gate_links W φ m B hd),
      (first_time hx).eventually hg,
      (first_time hx).eventually (Gauge.keep_all b.pos.1 hA hw)] with
      n hlaunch hface hread hl hg' hkeep
    intro k p h
    have hn : 1 < (x n).i.last+1-k := by have := h.last; omega
    have h₀ : p.Wide U A 0 := by
      intro a hu
      have hh := hlaunch p h a hu
      refine ⟨hh.1,fun j hj => ?_⟩
      rw [Nat.eq_zero_of_le_zero hj]
      exact hh.2
    obtain ⟨hn',v,hf⟩ := hface _ le_rfl (gate_clock h.length).1
    have hm := h.mark_zero hU (by omega) h₀ hg' hl hT v hf
      (hread hn' v _ (fun a ha => (hlaunch p h a ha).1))
    have hh := h.keep hn h₀ (hkeep _) hm
    exact ⟨hh,h.inspected hn hh⟩
  exact .of_forall fun _ _ _ hp => False.elim (hA hp.wide)

end Walk
end Critical.Shield.Method.Vary.MatrixStart
