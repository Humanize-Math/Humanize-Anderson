import PaperAlignment.VaryEntranceLip

/-! The physical measurement and the first gauge are compared on the
same strip. Continuity extends the mark comparison from small stopped
values throughout a bounded window of displacements. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEntranceGateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


open Batch
open Trajectory (Chart)
variable {T U : ℝ} {e : TailRange} {rates : Contact.Rates}
  {ι : Type*} {l : Filter ι} {u : ℝ} {x : ι → VaryEndpoint.Frame}


namespace Walk
variable {α : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}

theorem Control.mark_zero {p : Walk W m B f b k}
    (h : p.Control J A H r)
    (hU : 0 < U) (hn : 0 < f.i.last+1-k)
    (hd : p.Wide U A 0)
    (hg : GateStage W φ m B J b.B A H (f.i.stopLength 1) r)
    (hl : GateLinks W φ m B f.i.length)
    (hT : 4*(3/2*b.B) < T)
    {hn' : 0 < (⌊f.i.length⌋₊:ℝ)}
    (v : Mesh s.setup (f.i.stopLength 1) (micro (2+1) B f.i))
    (hf : ∀ c ∈ points (b.ends f.i), GateFace W φ m B T (firstSample W φ m B f hn' v c))
    (hread : let c := (p.plan A).base
      let F := firstSample W φ m B f hn' v
      (∀ j ≤ v.k, ∀ t ∈ v.arc j, |heightAt (F c) P j t| < 4*(3/2*b.B)*f.i.variance) →
      ∀ a : ℝ, |a| ≤ U →
      |m.terminalRead P (F c) - m.terminalRead P (F (c+f.i.width*a))| ≤ 1/2) :
    p.MarkNear U A 0 hn := by
  let c := (p.plan A).base
  let w := p.run.gauge 0 hn
  let F := firstSample W φ m B f hn' v
  have hR : w.Ridge J b.B A :=
    ⟨b.pos.1,by linarith only [h.wide,b.pos.1],fun _ hx =>
      h.radial _ ((f.i.stop_lower h.length h.last hn).trans_eq (w.at_length _).symm) (w.valid hx)⟩
  have hh (a : ℝ) (ha : |a| ≤ U) :=
    h.first_tip hn hg (hd a ha).1 ((hd a ha).2 0 le_rfl)
  have hdeep : |w.stopped b.B A (p.state 1 c)| ≤ b.B/3 := by
    have h₁ : 1 < f.i.last+1-k := by have := h.last; omega
    have hv : |reading (p.obs 0 c) P b.B A| ≤ b.B/3 := h.deep h₁
    rw [p.at_step hn] at hv
    exact hv
  have hz : |(0:ℝ)| ≤ U := by rw [abs_zero]; exact hU.le
  have ht₀ := (hh 0 hz).2
  rw [mul_zero,add_zero] at ht₀
  have tip := ht₀ (hdeep.trans (by linarith only [b.pos.1]))
  have hsmall := (first_height h.length le_rfl hT hg.window tip (hf c h.ready.1.1)).1
  have hcost := hread (fun j hj t hm => (hsmall j hj t hm).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [b.pos.1]) f.i.variance_pos))
  let Y : ℝ → State := fun a => p.state 1 (c+f.i.width*a)
  have hc : Continuous Y := (p.continuous 1).comp
    (show Continuous (fun a : ℝ => c+f.i.width*a) by fun_prop)
  have hlink : ∀ a : ℝ, |a| ≤ U →
      |w.mark (Y a)-m.terminalRead P (F (c+f.i.width*a))| ≤ 1/4 := by
    refine gate_hold (d:=d) A hg w hR hc hU.le (fun a ha => (hh a ha).1)
      (by simpa only [Y,mul_zero,add_zero] using hdeep)
      (fun a => m.terminalRead P (F (c+f.i.width*a))) ?_ ?_
    · simpa only [mul_zero,add_zero] using hcost
    intro a ha hs
    exact (first_height h.length le_rfl hT hg.window ((hh a ha).2 hs)
      (hf _ (hd a ha).1)).2 hl rfl
  intro a ha
  have hz' := hlink 0 hz
  simp only [Y,mul_zero,add_zero] at hz'
  have join {x y a b : ℝ} (h₁ : |x-a| ≤ 1/4) (h₂ : |y-b| ≤ 1/4)
      (h₃ : |b-a| ≤ 1/2) : |x-y| ≤ 1 := by
    rw [abs_sub_comm] at h₂ h₃
    exact (abs_sub_le x a y).trans
      ((add_le_add h₁ ((abs_sub_le a b y).trans (add_le_add h₃ h₂))).trans (by norm_num))
  exact join (hlink a ha) hz' (hcost a ha)

end Walk
end Critical.Shield.Method.Vary.MatrixStart
