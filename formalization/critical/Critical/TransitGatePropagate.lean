import Critical.TransitGateLow
import Critical.TransitGateGuard

/-! Continuation in a bounded interval of physical mass displacements,
using the stopped reading as the boundary test. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGatePropagateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {R U : ℝ}

private theorem reindex_stopped {N M : ℝ} (g : Gauge W φ m B N) (he : N = M) (x : State) :
    (reindex g he).stopped R A x = g.stopped R A x := by
  subst M
  rfl

theorem low_iff (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last) :
    p.Low A R i x j ↔
      |(p.centerGauge i hi (hj.trans_lt hl) j hj hl).stopped R A (p.vertexState i x j)| ≤
        21/50*R := by
  rw [centerGauge,reindex_stopped,p.vertex_interior hi (hj.trans_lt hl) _ hl,
    show i.last+1-j=i.last-j+1 by omega]
  exact ⟨fun h => h hi hj hl,fun h _ _ _ => h⟩

theorem propagate_low (hi : 1 ≤ i.length) (hj : k < j) (hl : j < i.last)
    (ht : f i = some t) (hstd : p.Standard)
    (hist : (p.plan f A i).History b (Seed.copy W 0) i)
    (hface : 100*b.B ≤ b.value (Seed.copy W 0) i (b.ends i).1 ∧
       100*b.B ≤ -b.value (Seed.copy W 0) i (b.ends i).2)
    (hA : 6*b.B ≤ A) (ctrl : Control W φ m 2 B J b.B A k)
    (hg : GateStage W φ m B J b.B A H (scale j) r)
    (hU : 0 < U)
    (hs : ∀ a : ℝ, |a| ≤ U → Trajectory.Body.Safe d.s.β J (scale j)
      (p.vertexState i ((p.plan f A i).base+i.width*a) j))
    (hnear : let v := p.installed f A z J
      ∀ a : ℝ, |a| ≤ U →
      let x := (v.plan i).base+i.width*a
      p.Low A b.B i x j →
      |v.localMean φ W d B s m j (v.record i x j) -
       v.localMean φ W d B s m j (v.record i (v.plan i).base j)| ≤ 1) :
    ∀ a : ℝ, |a| ≤ U → p.Low A b.B i ((p.plan f A i).base+i.width*a) j := by
  let c := (p.plan f A i).base
  let Y : ℝ → State := fun a => p.vertexState i (c+i.width*a) j
  have hY : Continuous Y := (p.vertex_continuous i j).comp
    (show Continuous (fun a : ℝ => c+i.width*a) by fun_prop)
  have he : Y 0 = p.vertexState i c j := by simp only [Y,mul_zero,add_zero]
  have hk := hj.trans hl
  let v := p.centerGauge i hi hk j hj.le hl
  have hD : v.Ridge J b.B A :=
    ⟨b.pos.1,by linarith only [hA,b.pos.1],fun _ hx =>
      ctrl _ ((scale_mono hj.le).trans_eq (v.at_length _).symm) (v.valid hx)⟩
  have h₀ : |v.stopped b.B A (Y 0)| ≤ b.B/3 := by
    have hn : i.last-j+1 < (p.plan f A i).k := by
      rw [p.selected f A hi hk t ht]
      change i.last-j+1 < i.last+1-k
      omega
    have hh := hist.deep hface hn
    rw [p.selected f A hi hk t ht] at hh
    let g := p.run i hi hk
    change |reading (g.observations (i.last-j) (t.plan g.observations A k).base) P b.B A| ≤ b.B/3 at hh
    rw [g.at_step (by omega : i.last-j < i.last+1-k)] at hh
    rw [he]
    unfold v c
    rw [centerGauge,reindex_stopped,p.vertex_interior hi hk _ hl,
      show i.last+1-j=i.last-j+1 by omega,p.selected f A hi hk t ht]
    exact hh
  have hsize : 1/Real.sqrt (scale j) ≤ d.s.β/256 := by linarith only [hg.links.small,s.beta]
  have hz : Trajectory.Body.Safe d.s.β J (scale j) (p.vertexState i c j) := by
    have hz := hs 0 (by rw [abs_zero]; exact hU.le)
    rwa [mul_zero,add_zero] at hz
  intro a ha
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |t*a| ≤ U := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ha
  have hw := hg.works v
  have hh := Gauge.gate_unbroken hw hg.window.radius hD (fun _ hx => hg.clock v hx)
    (fun z hz => hg.window.charge v.pos (by linarith only [v.pos]) (hw.clock z hz))
    (f := fun t => Y (t*a)) (hY.comp (continuous_id.mul continuous_const)).continuousOn
    (fun t ht => hs _ (hu t ht)) (by simpa only [zero_mul] using h₀) (by
      intro t ht hs'
      simp only [zero_mul,he]
      have hlow := (p.low_iff (R:=b.B) (x:=c+i.width*(t*a)) A hi hj.le hl).mpr hs'
      have h := hnear _ (hu t ht) hlow
      change |v.mark (p.vertexState i (c+i.width*(t*a)) j) - v.mark (p.vertexState i c j)| ≤ 1
      unfold v c
      rw [p.vertex_mark f A z hstd hi hj.le hl (hs _ (hu t ht)) hsize,
        p.vertex_mark f A z hstd hi hj.le hl hz hsize]
      exact h)
  simp only [one_mul] at hh
  exact (p.low_iff A hi hj.le hl).mpr hh

end Batch
end Critical.Shield.Method.Vary
