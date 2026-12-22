import Critical.TransitAdvance
import Critical.TransitResolve

/-! The retained readings give both the next comparison and
the guard for the entire suffix by descending induction. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSuffixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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


variable {u U : ℝ} {p f A z}

def Visible (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
    (z : Transit) (u U J : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ l, j ≤ l → l < i.last →
    (∀ n, l < n → n < i.last → ∀ a : ℝ, |a| ≤ U → |v.measuredShift i a n| ≤ 2*U+1) →
    (∀ n, l ≤ n → n < i.last → p.Passed f A z J U i n) ∧
    (∀ n, l ≤ n → n ≤ i.last → ∀ a : ℝ, |a| ≤ U → v.Guard i ((v.plan i).base+i.width*a) n) ∧
    ∀ a : ℝ, |a| ≤ U → v.Adjacent i ((v.plan i).base+i.width*a) l r.outerCost r.δ r.c

theorem Advance.visible (h : p.Advance f A z u U J) :
    p.Visible f A z u U J := by
  let v := p.installed f A z J
  filter_upwards [h] with j hj
  filter_upwards [hj] with i hi l hl hk hprev
  have aux (m : ℕ) : ∀ n, i.last-n ≤ m → l ≤ n → n < i.last → p.Passed f A z J U i n := by
    induction m with
    | zero => intro n hn _ hn'; omega
    | succ m ih =>
      intro n hn hh hu
      exact (hi n (hl.trans hh) hu (fun t ht => hprev t (hh.trans_lt ht))
        (fun t ht hu => ih t (by omega) (by omega) hu)).1
  have hall (n) (hn : l ≤ n) (hu : n < i.last) := aux (i.last-n) n le_rfl hn hu
  refine ⟨hall,?_,(hi l hl hk hprev (fun n hn => hall n hn.le)).2⟩
  intro n hn hu a ha
  rcases hu.eq_or_lt with rfl|hu
  · exact Chart.Guard.last ..
  exact (hall n hn hu a ha).2

theorem Visible.later (h : p.Visible f A z u U J) : p.Later f A z u U J := by
  filter_upwards [h] with j hj
  filter_upwards [hj] with i hi l hl hk hprev a ha
  exact ((hi l hl hk hprev).1 l le_rfl hk a ha).1


end Batch
end Critical.Shield.Method.Vary
