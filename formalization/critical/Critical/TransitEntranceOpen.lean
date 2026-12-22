import Critical.TransitEntrance
import Critical.TransitReadTests

/-! The first displacement comparison makes the shot available
for the synchronized readings on the two entrance strips. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEntranceOpenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {u U T H : ℝ} {e : TailRange} {rates : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem top_read (hf : MeasuredFamily W φ m u B J A b f)
    (hp : p.OuterReads f A u J)
    (hj : b.M < J) (hβ : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k)
    (hr : Control W φ m 2 B J b.B A k)
    (data : Tilt.Data W φ m 2 B J T rates e H) (hT : 5*b.B < T) (ha : T ≤ A)
    (hA : 6*b.B ≤ A)
    (hw : ∀ᶠ N in atTop, ∀ s : Gauge W φ m B N, s.Works J b.B)
    (hh : p.Reached u J A f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hfirst : p.FirstComparison f A u U J) :
    p.TopRead f A z u U J := by
  let v := p.installed f A z J
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Gauge.keep_all b.pos.1 hA hw)
  filter_upwards [hf,hh,history,b.faces (Seed.copy W 0),hfirst,hp,
    p.displaced_launch f A z data hj hT ha U hf history,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (max 1 (4*N))),
    (v.model φ (Seed.copy W 0)).diverges.eventually (eventually_gt_atTop k)] with i
      ⟨t,he,_⟩ h hist hs h₀ hpair h₃ hsize hv
  intro l hl a hu
  obtain ⟨hi,hsize'⟩ := max_le_iff.mp hsize
  change k < i.last at hv
  let g := p.run i hi hv
  have hh : g.Step t J A := h hi hv t he
  have hn : 1 < i.last+1-k := by omega
  have hist' := hist.some
  have hd := h₃ t he
  rw [p.selected f A hi hv t he] at hist' hd
  have hm (n : ℕ) (hnl : n < 1) : N ≤ i.stopLength (n+1) := by
    rw [show n=0 by omega,zero_add,Cutoff.stopLength]
    linarith only [hsize',scale_pos i.last]
  have hc := hh.prefix_safe (U:=U) hi hv hA hβ ht hr hist' hs hn
    (fun n hnl hnk => hN _ (hm n hnl) (g.gauge n hnk)) hd
  have he' : (p.plan f A i) = t.plan g.observations A k := p.selected f A hi hv t he
  rw [← he'] at hc
  have hpre (n : ℕ) (hn' : n < 1) (hkn : n < i.last+1-k)
      (hh : g.Inspected J U (p.plan f A i).base n) :
      g.Near U (p.plan f A i).base n hkn := by
    have hz : n = 0 := by omega
    subst n
    exact h₀ hi hv hh
  obtain ⟨hF,_⟩ := hc hpre
  let x := (p.plan f A i).base+i.width*a
  have hx : Critical.Shooting.points (x,x) = {x} := Icc_self _
  have harr : Arrived t g.observations A 1 {x} := by
    rw [← hx]
    refine hh.passages.arrived hi hv hA hr le_rfl ?_ hn.le ?_
    · rw [hx]
      exact singleton_subset_iff.mpr (h₃ t he a hu).1
    intro n hnl
    rw [hx]
    intro y hy
    rw [mem_singleton_iff.mp hy,← he']
    exact hF n hnl a hu
  exact hpair hi hv t he x harr z l hl


end Batch
end Critical.Shield.Method.Vary
