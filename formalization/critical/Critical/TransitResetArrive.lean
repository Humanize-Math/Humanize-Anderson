import Critical.TransitVisible
import Critical.TransitResetKeep

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitResetArriveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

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

def Accepted (u U J : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ l, j ≤ l → l < i.last →
    (∀ n, l < n → n < i.last → ∀ a : ℝ, |a| ≤ U → |v.measuredShift i a n| ≤ 2*U+1) →
    ∀ a : ℝ, |a| ≤ U →
      let x := (v.plan i).base+i.width*a
      Inside i.length (Trajectory.Body.entry i x) ∧
        ∃ t : Launch W i b, f i = some t ∧ ∀ hi hk,
          Arrived t (p.run i hi hk).observations A (i.last-l) {x}

theorem accept (hstd : p.Standard) (hb : 0 < B) (hU : 0 < U)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hm : ∀ v, p.Mounted v u J A f)
    (hj : b.M < J) (hβ : 2*d.s.β ≤ 1) (ht : 30/d.s.β ≤ scale k)
    (hr : Control W φ m 2 B J b.B A k)
    (data : Tilt.Data W φ m 2 B J T rates e H) (hT : 5*b.B < T) (ha : T ≤ A)
    (hA : 6*b.B ≤ A)
    (hw : ∀ᶠ N in atTop, ∀ s : Gauge W φ m B N, s.Works J b.B)
    (hh : p.Reached u J A f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hfirst : p.FirstComparison f A u U J) (hvis : p.Visible f A z u U J) :
    p.Accepted f A z u U J := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Gauge.keep_all b.pos.1 hA hw)
  filter_upwards [p.mark_of_guard f A z hstd hb hU hm,hvis,eventually_ge_atTop k,
    scale_tendsto.eventually (eventually_ge_atTop N)] with j hmark hvisible hk hsize
  filter_upwards [hf,hh,history,b.faces (Seed.copy W 0),hfirst,hvisible,hmark,
    p.displaced_launch f A z data hj hT ha U hf history,entry_valid b s.beta hj u,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop 1)] with i
      ⟨t,he,_⟩ h hist hs h₀ h₁ h₂ h₃ hentry hi
  intro l hj hl hprev a hu
  have hpost (n) (hn : l < n) (hl' : n < i.last) :=
    (h₁ l hj hl hprev).1 n hn.le hl'
  have hv := (hk.trans hj).trans_lt hl
  let g := p.run i hi hv
  have hh : g.Step t J A := h hi hv t he
  have hn : i.last-l < i.last+1-k := by omega
  have hist' := hist.some
  have hd := h₃ t he
  rw [p.selected f A hi hv t he] at hist' hd
  have hc := hh.prefix_safe (U:=U) hi hv hA hβ ht hr hist' hs hn
    (fun n hnl hnk => hN _ (hsize.trans (i.stop_lower hi (hj.trans_lt hl)
      (by omega : n < i.last+1-j))) (g.gauge n hnk)) hd
  have he' : (p.plan f A i) = t.plan g.observations A k := p.selected f A hi hv t he
  rw [← he'] at hc
  have hpre (n : ℕ) (hn' : n < i.last-l) (hkn : n < i.last+1-k)
      (hh : g.Inspected J U (p.plan f A i).base n) :
      g.Near U (p.plan f A i).base n hkn := by
    by_cases hz : n = 0
    · subst n
      exact h₀ hi hv hh
    let m' := i.last-n
    have hu' : l < m' := by unfold m'; omega
    have hh' : m' < i.last := by unfold m'; omega
    have heq : i.last-m' = n := by unfold m'; omega
    have hsafe := p.to_vertex hi hv hh' (J:=J) (U:=U) (c:=(p.plan f A i).base)
      (by rw [heq]; exact hh)
    have hmark := h₂ hi m' (hj.trans hu'.le) ((hk.trans hj).trans hu'.le) hh'
      hsafe (fun a ha => (hpost _ hu' hh' a ha).2) (hprev _ hu' hh')
    have hnear := p.to_descent hi ((hk.trans hj).trans hu'.le) hh'
      (U:=U) (c:=(p.plan f A i).base) hmark
    simpa only [heq] using hnear
  have hF := (hc hpre).1
  let x := (p.plan f A i).base+i.width*a
  have hx : Critical.Shooting.points (x,x) = {x} := Icc_self _
  have harr : Arrived t g.observations A (i.last-l) {x} := by
    rw [← hx]
    refine hh.passages.arrived hi hv hA hr le_rfl ?_ hn.le ?_
    · rw [hx]
      exact singleton_subset_iff.mpr (h₃ t he a hu).1
    intro n hnl
    rw [hx]
    intro y hy
    rw [mem_singleton_iff.mp hy,← he']
    exact hF n hnl a hu
  exact ⟨(hentry _ (h₃ t he a hu).1).toInside,t,he,fun _ _ => harr⟩

end Batch
end Critical.Shield.Method.Vary

