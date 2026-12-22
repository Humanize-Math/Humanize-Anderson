import Critical.TransitMark
import Critical.TransitShift

/-! Identification of the gauge indexed by descent count with
the one indexed by the dyadic length of the physical record. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTurnInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {U c : ℝ}

theorem to_vertex (hi : 1 ≤ i.length) (hk : k < i.last) (hl : j < i.last)
    (h : (p.run i hi hk).Inspected J U c (i.last-j)) :
    ∀ a : ℝ, |a| ≤ U → Trajectory.Body.Safe d.s.β J (scale j) (p.vertexState i (c+i.width*a) j) := by
  intro a ha
  have hh := h a ha
  rw [dyadic_index hl] at hh
  rw [p.vertex_interior hi hk _ hl,show i.last+1-j=i.last-j+1 by omega]
  exact hh

private theorem reindex_mark {N M : ℝ} (g : Gauge W φ m B N) (he : N = M) (x : State) :
    (reindex g he).mark x = g.mark x := by
  subst M
  rfl

theorem to_descent (hi : 1 ≤ i.length) (hk : k ≤ j) (hl : j < i.last)
    (h : let w := p.centerGauge i hi (hk.trans_lt hl) j hk hl
         ∀ a : ℝ, |a| ≤ U →
           |w.mark (p.vertexState i (c+i.width*a) j)-w.mark (p.vertexState i c j)| ≤ 1) :
    (p.run i hi (hk.trans_lt hl)).Near U c (i.last-j) (by omega) := by
  intro a ha
  have hh := h a ha
  rw [centerGauge,reindex_mark,reindex_mark,p.vertex_interior hi (hk.trans_lt hl) _ hl,
    p.vertex_interior hi (hk.trans_lt hl) _ hl,show i.last+1-j=i.last-j+1 by omega] at hh
  exact hh

def FirstComparison (u U J : ℝ) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ hi hk,
    let g := p.run i hi hk
    let c := (p.plan f A i).base
    g.Inspected J U c 0 → g.Near U c 0 (by omega)

def Later (u U J : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ l, j ≤ l → l < i.last →
    (∀ n, l < n → n < i.last → ∀ a : ℝ, |a| ≤ U → |v.measuredShift i a n| ≤ 2*U+1) →
    ∀ a : ℝ, |a| ≤ U →
      let x := (p.plan f A i).base+i.width*a
      p.Cleared z J i x l


end Batch
end Critical.Shield.Method.Vary
