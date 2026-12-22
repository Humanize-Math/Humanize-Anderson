import Critical.TransitGateActualRead

/-! Any nonfinal shot of the central mass has the full preceding
history and is strictly inside the smaller interval used for transport. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateBaselineInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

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

open Trajectory.Chart MeanPath




variable {rates : Contact.Rates} {u : ℝ}


variable {e : TailRange}

variable {ρ : ℝ} {t : Launch W i b}
open Critical.Shooting

theorem baseline {n : ℕ} (hi : 1 ≤ i.length) (hk : k < i.last)
    (ht : f i = some t)
    (hstep : (p.run i hi hk).Step t J A)
    (hA : 6*b.B ≤ A) (ctrl : Control W φ m 2 B J b.B A k)
    (hist : (p.plan f A i).History b (Seed.copy W 0) i)
    (hs : 100*b.B ≤ b.value (Seed.copy W 0) i (b.ends i).1 ∧
       100*b.B ≤ -b.value (Seed.copy W 0) i (b.ends i).2)
    (hn : n+1 < i.last+1-k) :
    let a := (p.plan f A i).base
    let g := p.run i hi hk
    Arrived t g.observations A n {a} ∧
      |(g.gauge n (by omega)).stopped b.B A (g.body (n+1) a)| ≤ 21/50*b.B := by
  rw [p.selected f A hi hk t ht] at hist ⊢
  intro a g
  let v := t.plan g.observations A k
  have hh := (hist.ready hs).1
  constructor
  · have he : points (a,a) = {a} := Icc_self _
    rw [← he]
    refine hstep.passages.arrived hi hk hA ctrl le_rfl ?_ (by omega) ?_
    · rw [he]
      exact singleton_subset_iff.mpr hh.1
    intro l hl z hz
    rw [he,mem_singleton_iff] at hz
    subst z
    exact hh.2 _ (show l ≤ i.last+1-k by omega)
  have h₀ : n+1 < v.k := hn
  have hu : |reading (g.observations n a) P b.B A| ≤ b.B/3 := hist.deep hs h₀
  rw [g.at_step (show n < i.last+1-k by omega),Function.comp_apply] at hu
  exact hu.trans (by linarith only [b.pos.1])

end Batch
end Critical.Shield.Method.Vary
