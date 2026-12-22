import Critical.TransitGateInterior
import Critical.TransitGateFirstPrice

/-! The second recorded point lies on a full dyadic scale, even when
the first recorded point cuts the interior of a strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateNextInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {H ρ : ℝ} {t : Launch W i b}

private theorem mark_same {N M : ℝ} (g : Gauge W φ m B N) (he : N = M) (x : State) :
    (reindex g he).mark x = g.mark x := by
  subst M
  rfl

theorem held_next
    (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j+1 = i.last)
    (hstd : p.Standard)
    (hc : (p.run i hi (by omega)).GateCourse t A J H r)
    (hn : 1 < i.last+1-k)
    (hz : Arrived t (p.run i hi (by omega)).observations A 1 {x})
    (hh : let g := p.run i hi (by omega)
      Descent.HeldAt W φ m B J b.B (i.stopLength 2) (scale i.last)
        (g.upperState hi (by omega) x) ((g.gauge 1 hn).mark (g.body 2 x)) ρ) :
    let v := p.installed f A z J
    Descent.HeldAt W φ m B J b.B (scale j) (scale i.last) (p.vertexState i x i.last)
      (v.localMean φ W d B s m j (v.record i x j)) ρ := by
  intro v
  have hk : k < i.last := by omega
  have hj' : j < i.last := by omega
  have hlo : i.stopLength (1+1) = scale j := by
    rw [Cutoff.stopLength,← hl,Nat.add_sub_cancel]
  have hid : i.last+1-j = 2 := by omega
  have hlow : Trajectory.Body.Safe d.s.β J (scale j) (p.vertexState i x j) := by
    have hu := (hc.state hn hz).1
    rw [hlo] at hu
    rw [p.vertex_interior hi hk _ hj',hid]
    exact hu
  have he : 1/Real.sqrt (scale j) ≤ d.s.β/256 := by
    have hk' := (hc.stages 1 hn).links.small
    rw [hlo] at hk'
    linarith only [hk',s.beta]
  rw [← p.vertex_mark f A z hstd hi hj hj' hlow he,centerGauge,mark_same,
    p.vertex_interior hi hk _ hj',hid,p.vertex_top hi hk,← hlo]
  have same {n : ℕ} (hn' : n < i.last+1-k) (he : n = 1) :
      ((p.run i hi hk).gauge n hn').mark ((p.run i hi hk).body 2 x) =
        ((p.run i hi hk).gauge 1 hn).mark ((p.run i hi hk).body 2 x) := by
    subst n
    rfl
  rw [same _ (show i.last-j=1 by omega)]
  exact hh

end Batch
end Critical.Shield.Method.Vary
