import Critical.TransitRegistered
import Critical.TransitFullTop

/-! On returning branches it suffices to check only the newly sampled
shooting value. At the entrance there is one additional initial sweep. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitReturnMarkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory.Chart MeanPath


def NewMark (i : Cutoff) (x : ℝ) (l : ℕ) : Prop :=
  let v := p.plan f A i
  (l+1 = i.last → x ∈ Critical.Shooting.points (b.ends i) ∧ |v.F 0 x| ≤ b.B) ∧
  |v.F (i.last-l) x| ≤ b.B

def ReturnMarks (rates : Contact.Rates) (u J : ℝ) : Prop :=
  let v := p.registered f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (v.plan i).Safe (v.plan i).base → ∀ x l, j ≤ l → l < i.last →
      v.valid i x (l+1) → v.Guard i x (l+1) →
      v.Launches φ W s.half.half m.half.half i x (l+1) B (Outer.threshold φ + 1) rates →
      p.NewMark f A i x l ∧ v.ReturnLines φ W d B s m i x l 7

variable {p f A z} {t : Launch W i b}

theorem NewMark.arrived (h : p.NewMark f A i x j)
    (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (he : f i = some t) (ha : 6*b.B ≤ A)
    (hw : (p.run i hi (hj.trans_lt hl)).Step t J A)
    (hr : Control W φ m 2 B J b.B A k)
    (hv : p.Present f A i x (j+1)) :
    Arrived t (p.run i hi (hj.trans_lt hl)).observations A (i.last-j) {x} := by
  let g := p.run i hi (hj.trans_lt hl)
  have hn : i.last-j < i.last+1-k := by omega
  have hx : Critical.Shooting.points (x,x) = {x} := Icc_self _
  have hs : p.plan f A i = t.plan g.observations A k := p.selected f A hi _ t he
  have hprev : x ∈ Critical.Shooting.points (b.ends i) ∧
      ∀ l < i.last-j, |(t.plan g.observations A k).F l x| ≤ b.B := by
    rcases Nat.eq_or_lt_of_le hl with ht|ht
    · obtain ⟨hd,h₀⟩ := h.1 ht
      refine ⟨hd,?_⟩
      intro l hll
      rw [show l = 0 by omega,← hs]
      exact h₀
    obtain ⟨t',he',hh⟩ := hv ht
    have hte := Option.some.inj (he'.symm.trans he)
    subst t'
    have hpre := hh hi (hj.trans_lt hl)
    refine ⟨hpre.domain (mem_singleton x),?_⟩
    rintro (_|l) hll
    · exact hpre.first x (mem_singleton x)
    exact hpre.values l (by omega) x (mem_singleton x)
  rw [← hx]
  refine hw.passages.arrived hi (hj.trans_lt hl) ha hr le_rfl ?_ hn.le ?_
  · rw [hx]
    exact singleton_subset_iff.mpr hprev.1
  intro l hll y hy
  rw [hx,mem_singleton_iff] at hy
  subst y
  rcases hll.eq_or_lt with rfl|hll
  · rw [← hs]
    exact h.2
  exact hprev.2 l hll

end Batch
end Critical.Shield.Method.Vary
