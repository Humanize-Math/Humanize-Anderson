import Critical.TransitSustain

/-! Prefix induction at all displaced masses. Each comparison is
used only at points already reached by the differential equation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitShiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath

open Critical.Shooting
variable {i : Cutoff} {k n : ℕ} {b : MassBox φ} {t : Launch W i b}
  {A R U : ℝ}


namespace Descent
variable {p : Descent W φ m B i k}

def Inspected (p : Descent W φ m B i k) (J U c : ℝ) (n : ℕ) :=
  ∀ a : ℝ, |a| ≤ U → Trajectory.Body.Safe β J (i.stopLength (n+1)) (p.body (n+1) (c+i.width*a))

def Near (p : Descent W φ m B i k) (U c : ℝ) (n : ℕ) (hn : n < i.last+1-k) :=
  let w := p.gauge n hn
  let g := p.body (n+1)
  ∀ a : ℝ, |a| ≤ U → |w.mark (g (c+i.width*a))-w.mark (g c)| ≤ 1

theorem Step.inspected (h : p.Step t J A)
    (hl : 1 ≤ i.length) (hv : k < i.last) (hA : 6*b.B ≤ A)
    (hr : Control W φ m 2 B J b.B A k)
    (hn : n < i.last+1-k) :
    let x := t.plan p.observations A k
    (∀ a : ℝ, |a| ≤ U → x.base+i.width*a ∈ points (b.ends i)) →
    (∀ l ≤ n, ∀ a : ℝ, |a| ≤ U → |x.F l (x.base+i.width*a)| ≤ b.B) →
    p.Inspected J U x.base n := by
  intro x hd hg a ha
  let y := x.base+i.width*a
  have he : points (y,y) = {y} := Icc_self _
  have hh := h.passages.arrived (I:=(y,y)) hl hv hA hr le_rfl
    (by rw [he]; exact singleton_subset_iff.mpr (hd a ha)) hn.le
    (fun l hj => by
      rw [he]
      intro z hz
      rw [mem_singleton_iff.mp hz]
      exact hg l hj a ha)
  rw [he] at hh
  exact (h n hn y hh).1

theorem Step.prefix_safe (h : p.Step t J A)
    (hl : 1 ≤ i.length) (hv : k < i.last) (hA : 6*b.B ≤ A)
    (hb : 2*β ≤ 1) (ht : 30/β ≤ scale k) (hr : Control W φ m 2 B J b.B A k)
    (hist : (t.plan p.observations A k).History b (Seed.copy W 0) i)
    (hs : 100*b.B ≤ b.value (Seed.copy W 0) i (b.ends i).1 ∧
       100*b.B ≤ -b.value (Seed.copy W 0) i (b.ends i).2)
    (hn : n < i.last+1-k)
    (hw : ∀ l < n, ∀ h, (p.gauge l h).Sustains J b.B A) :
    let x := t.plan p.observations A k
    (∀ a : ℝ, |a| ≤ U → x.base+i.width*a ∈ points (b.ends i) ∧ |t.F (x.base+i.width*a)| ≤ b.B) →
    (∀ l < n, ∀ h, p.Inspected J U x.base l → p.Near U x.base l h) →
    (∀ l ≤ n, ∀ a : ℝ, |a| ≤ U → |x.F l (x.base+i.width*a)| ≤ b.B) ∧
      p.Inspected J U x.base n := by
  intro x hd hm
  have hh (l) (hj : l ≤ n) : ∀ a : ℝ, |a| ≤ U → |x.F l (x.base+i.width*a)| ≤ b.B := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      cases l with
      | zero => exact fun a ha => (hd a ha).2
      | succ l =>
        have hg := h.inspected hl hv hA hr (show l < i.last+1-k by omega)
          (fun a ha => (hd a ha).1) (fun j hj' => ih j (by omega) (by omega))
        exact h.shift hl hv hA hb ht hr hist hs (hj.trans_lt hn)
          (hw l hj _) hg (hm l hj _ hg)
  exact ⟨hh,h.inspected hl hv hA hr hn (fun a ha => (hd a ha).1) hh⟩

end Descent
end Critical.Shield.Method.Vary
