import Critical.TransitGateNext
import Critical.TransitGateBaseline

/-! Read back a physical node from the observed descent without imposing
any restriction on the mass distance. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateRecoverInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting


theorem vertex_safe
    (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (hc : (p.run i hi (by omega)).GateCourse t A J H r)
    (hz : Arrived t (p.run i hi (by omega)).observations A (i.last-j) {x}) :
    Trajectory.Body.Safe d.s.β J (scale j) (p.vertexState i x j) := by
  have hk : k < i.last := hj.trans_lt hl
  have hn : i.last-j < i.last+1-k := by omega
  have h := (hc.state hn hz).1
  rw [dyadic_index hl] at h
  rw [p.vertex_interior hi hk _ hl,show i.last+1-j=i.last-j+1 by omega]
  exact h

private theorem mark_recover {N M : ℝ} (g : Gauge W φ m B N) (he : N = M) (x : State) :
    (reindex g he).mark x = g.mark x := by
  subst M
  rfl

theorem held_complete
    (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j+1 < i.last)
    (hstd : p.Standard)
    (hc : (p.run i hi (by omega)).GateCourse t A J H r)
    (hz : Arrived t (p.run i hi (by omega)).observations A (i.last-j) {x})
    (hh : let n := i.last-j
      let g := p.run i hi (by omega)
      Descent.HeldAt W φ m B J b.B (i.stopLength (n+1)) (i.stopLength n)
        (g.body n x) ((g.gauge n (by unfold n;omega)).mark (g.body (n+1) x)) ρ) :
    let v := p.installed f A z J
    Descent.HeldAt W φ m B J b.B (scale j) (scale (j+1)) (p.vertexState i x (j+1))
      (v.localMean φ W d B s m j (v.record i x j)) ρ := by
  intro v
  have hk : k < i.last := by omega
  have hj' : j < i.last := by omega
  let n := i.last-j
  have hn : n < i.last+1-k := by unfold n;omega
  have hidx : i.last+1-(j+1) = n := by unfold n;omega
  have hlo : i.stopLength (n+1) = scale j := dyadic_index hj'
  have hhi : i.stopLength n = scale (j+1) := by
    rw [show n=i.last-(j+1)+1 by unfold n;omega,dyadic_index hl]
  have hlow := p.vertex_safe (x:=x) A hi hj hj' hc hz
  have he : 1/Real.sqrt (scale j) ≤ d.s.β/256 := by
    have hk' := (hc.stages n hn).links.small
    rw [hlo] at hk'
    linarith only [hk',s.beta]
  rw [← p.vertex_mark f A z hstd hi hj hj' hlow he,centerGauge,mark_recover,
    p.vertex_interior hi hk _ hj',p.vertex_interior hi hk _ hl,hidx,
    show i.last+1-j=n+1 by unfold n;omega]
  rw [← hlo,← hhi]
  exact hh

end Batch
end Critical.Shield.Method.Vary
