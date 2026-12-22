import Critical.TransitGateRecover
import Critical.TransitGateCutPrices

/-! Obtain the central reading from the lower endpoint, including
the two pieces of the first dyadic interval. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateCentralInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem central_strip {V : ℝ} (hi : 1 ≤ i.length) (hj : k < j) (hl : j < i.last)
    (ht : f i = some t)
    (hstep : (p.run i hi (by omega)).Step t J A)
    (hA : 6*b.B ≤ A) (ctrl : Control W φ m 2 B J b.B A k)
    (hist : (p.plan f A i).History b (Seed.copy W 0) i)
    (hs : 100*b.B ≤ b.value (Seed.copy W 0) i (b.ends i).1 ∧
       100*b.B ≤ -b.value (Seed.copy W 0) i (b.ends i).2)
    (hstd : p.Standard)
    (hc : (p.run i hi (by omega)).GateCourse t A J H r)
    (hρ : 0 < ρ) (hβ : ρ < d.s.β/120)
    (hdec : Descent.DecayWindow d.s.β ρ (scale j) r)
    (hres : GateReserve d.s.β ρ (i.stopLength 2) V r)
    (ho : GateSight W φ m B J b.B (i.stopLength 1) r)
    (ho' : GateSight W φ m B J b.B (i.stopLength 2) r) :
    let v := p.installed f A z J
    let x := (v.plan i).base
    Descent.HeldAt W φ m B J b.B (scale j) (scale (j+1)) (p.vertexState i x (j+1))
      (v.localMean φ W d B s m j (v.record i x j)) ρ := by
  intro v x
  have hk : k < i.last := hj.trans hl
  let g := p.run i hi hk
  have ridge {N : ℝ} (w : Gauge W φ m B N) (hN : scale k ≤ N) : w.Ridge J b.B A :=
    ⟨b.pos.1,by linarith only [hA,b.pos.1],fun _ hx =>
      ctrl _ (hN.trans_eq (w.at_length _).symm) (w.valid hx)⟩
  rcases Nat.eq_or_lt_of_le hl with h|h
  · have hn : 1 < i.last+1-k := by omega
    obtain ⟨ha,hu⟩ := p.baseline f A (n:=1) hi hk ht hstep hA ctrl hist hs (by omega)
    have h₀ := hc.second_lower ho ho' hres ha hρ hβ hn
      (ridge (g.gauge _ hn) (i.stop_lower hi hk hn)) hu
    change j+1 = i.last at h
    rw [h]
    exact p.held_next f A z hi hj.le h hstd hc hn ha h₀
  let n := i.last-j
  have hn : n < i.last+1-k := by unfold n;omega
  obtain ⟨ha,hu⟩ := p.baseline f A (n:=n) hi hk ht hstep hA ctrl hist hs (by unfold n;omega)
  have hd : Descent.DecayWindow d.s.β ρ (i.stopLength (n+1)) r := by
    rw [show i.stopLength (n+1) = scale j from dyadic_index hl]
    exact hdec
  have h₀ := hc.from_lower hn hρ hβ hd ha (ridge (g.gauge _ hn) (i.stop_lower hi hk hn)) hu
  exact p.held_complete f A z hi hj.le h hstd hc ha h₀

end Batch
end Critical.Shield.Method.Vary
