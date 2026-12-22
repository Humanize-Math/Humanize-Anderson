import PaperAlignment.VaryEntranceBuffer
import Critical.TransitSustain

/-! Continuation of the displaced matrix run through any collection of
strips on which the scalar mark stays within one unit of the central mark.
All safety qualifications are derived before using the next mark. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEntrancePrefixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {p : Walk W m B f b k} {U : ℝ}

def Wide (p : Walk W m B f b k) (U A : ℝ) (n : ℕ) : Prop :=
  ∀ a : ℝ, |a| ≤ U → let z := (p.plan A).base+f.i.width*a
    z ∈ points (b.ends f.i) ∧ ∀ l ≤ n, |(p.plan A).F l z| ≤ b.B

def Inspect (p : Walk W m B f b k) (U A J : ℝ) (n : ℕ) : Prop :=
  ∀ a : ℝ, |a| ≤ U → Trajectory.Body.Safe β J (f.i.stopLength (n+1))
    (p.state (n+1) ((p.plan A).base+f.i.width*a))

def MarkNear (p : Walk W m B f b k) (U A : ℝ) (n : ℕ) (hn : n < f.i.last+1-k) : Prop :=
  let w := p.run.gauge n hn
  let c := (p.plan A).base
  ∀ a : ℝ, |a| ≤ U →
    |w.mark (p.state (n+1) (c+f.i.width*a))-w.mark (p.state (n+1) c)| ≤ 1

theorem Control.inspected (h : p.Control J A H r)
    (hn : n < f.i.last+1-k) (hw : p.Wide U A n) : p.Inspect U A J n := by
  intro a ha
  have he := hw a ha
  exact (h.land hn (h.stem hn.le he.1 he.2)).2.1

theorem Control.keep (h : p.Control J A H r)
    (hn : n+1 < f.i.last+1-k) (hw : p.Wide U A n)
    (hs : (p.run.gauge n (by omega)).Sustains J b.B A)
    (hm : p.MarkNear U A n (by omega)) : p.Wide U A (n+1) := by
  have hj := Nat.lt_of_succ_lt hn
  have hv := h.inspected hj hw
  have hi := h.selected hj
  have ht : |reading (p.obs n (p.plan A).base) P b.B A| ≤ 17/20*b.B :=
    h.strict_previous hn
  change Interior (p.obs n (p.plan A).base) P b.B
    (reading (p.obs n (p.plan A).base) P b.B A) at hi
  intro a ha
  refine ⟨(hw a ha).1,fun j hj' => ?_⟩
  rcases Nat.eq_or_lt_of_le hj' with rfl | hl
  · change |reading (p.obs n ((p.plan A).base+f.i.width*a)) P b.B A| ≤ b.B
    rw [p.at_step hj] at ht hi ⊢
    exact hs.shift (i:=f.i) (c:=(p.plan A).base) (p.continuous (n+1)) hi ht hv hm a ha
  exact (hw a ha).2 _ (Nat.le_of_lt_succ hl)

theorem Control.wide_prefix (h : p.Control J A H r)
    (hn : n < f.i.last+1-k) (h₀ : p.Wide U A 0)
    (hs : ∀ j < n, ∀ h, (p.run.gauge j h).Sustains J b.B A)
    (hm : ∀ j < n, ∀ h, p.Inspect U A J j → p.MarkNear U A j h) :
    p.Wide U A n ∧ p.Inspect U A J n := by
  have he (l) (hl : l ≤ n) : p.Wide U A l := by
    induction l with
    | zero => exact h₀
    | succ l ih =>
      have hw := ih (Nat.le_of_succ_le hl)
      exact h.keep (hl.trans_lt hn) hw (hs l hl _)
        (hm l hl _ (h.inspected (by omega) hw))
  exact ⟨he n le_rfl,h.inspected hn (he n le_rfl)⟩

end Walk
end Critical.Shield.Method.Vary.MatrixStart
