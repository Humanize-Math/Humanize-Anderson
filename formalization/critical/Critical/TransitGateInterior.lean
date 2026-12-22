import Critical.TransitGateValues
import Critical.TransitTurn

/-! Reindex the transported mean on a full dyadic strip. The
stopped measurement on the next vertex is obtained at the same time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateInteriorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem mark_reindexed {N M : ℝ} (g : Gauge W φ m B N) (he : N = M) (x : State) :
    (reindex g he).mark x = g.mark x := by
  subst M
  rfl

theorem held_interior
    (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j+1 < i.last)
    (hstd : p.Standard)
    (hc : (p.run i hi (by omega)).GateCourse t A J H r)
    (hρ : 0 < ρ) (hβ : ρ < d.s.β/120)
    (hd : Descent.DecayWindow d.s.β ρ (scale j) r)
    (ha : 6*b.B ≤ A)
    (hsize : ScanSize φ d.s.β rates b.B)
    (hv : (p.installed f A z J).valid i x (j+1))
    (h : (p.installed f A z J).Launches φ W s.half.half m.half.half
      i x (j+1) B (Outer.threshold φ + 1) rates)
    (hz : Arrived t (p.run i hi (by omega)).observations A (i.last-j) {x}) :
    let v := p.installed f A z J
    Descent.HeldAt W φ m B J b.B (scale j) (scale (j+1)) (p.vertexState i x (j+1))
      (v.localMean φ W d B s m j (v.record i x j)) ρ := by
  intro v
  have hs := ((p.installed_next f A z hl).mp hv).1.1
  have hu : ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ + 1) rates
      (v.point (j+1) (v.record i x (j+1))) := interior_launch rfl hl h
  rw [p.vertex_record f A z hi (Nat.le_succ_of_le hj) hl hs] at hu
  have hk : k < i.last := by omega
  have hj' : j < i.last := by omega
  let g := p.run i hi hk
  let n := i.last-j
  have hn : n < i.last+1-k := by unfold n;omega
  have hidx : i.last+1-(j+1) = n := by unfold n;omega
  have hlo : i.stopLength (n+1) = scale j := dyadic_index hj'
  have hhi : i.stopLength n = scale (j+1) := by
    rw [show n=i.last-(j+1)+1 by unfold n;omega,dyadic_index hl]
  have hp : 0 < i.stopLength n := hhi.symm ▸ scale_pos _
  have hx : ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ + 1) rates
      (record hp (g.body n x)) := by
    rw [p.vertex_interior hi hk _ hl,hidx] at hu
    have aux {M L : ℝ} (e : M = L) (hm : 0 < M) (hl : 0 < L)
        (y : State) (hh : ActivePoint φ W s.half.half m.half.half B
          (Outer.threshold φ + 1) rates (record hl y)) :
        ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ + 1) rates
          (record hm y) := by subst L;exact hh
    exact aux hhi hp (scale_pos _) _ hu
  have hd' : Descent.DecayWindow d.s.β ρ (i.stopLength (n+1)) r := by rwa [hlo]
  have hh := (hc.from_upper hn hρ hβ hd' hz ha hp hx hsize.2).2
  have hlow : Trajectory.Body.Safe d.s.β J (scale j) (p.vertexState i x j) := by
    have hu := (hc.state hn hz).1
    rw [hlo] at hu
    rw [p.vertex_interior hi hk _ hj',show i.last+1-j=n+1 by unfold n;omega]
    exact hu
  have he : 1/Real.sqrt (scale j) ≤ d.s.β/256 := by
    have hk' := (hc.stages n hn).links.small
    rw [hlo] at hk'
    linarith only [hk',s.beta]
  rw [← p.vertex_mark f A z hstd hi hj hj' hlow he,centerGauge,mark_reindexed,
    p.vertex_interior hi hk _ hj',p.vertex_interior hi hk _ hl,hidx,
    show i.last+1-j=n+1 by unfold n;omega]
  rw [← hlo,← hhi]
  exact hh

end Batch
end Critical.Shield.Method.Vary
