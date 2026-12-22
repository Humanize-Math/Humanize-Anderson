import Critical.TangentFlowPulseJump
import Critical.TangentFlowPulseCount

/-! Propagating the early observation through a bounded number
of smooth arcs and mask jumps, at a fixed heat time. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar

variable {i : ℕ} {u t l A D K : ℝ}


def narrowCost (K B D A : ℝ) : ℕ → ℝ
  | 0 => Arc.upgrade K A D
  | n+1 => Arc.upgrade K (4*(narrowCost K B D A n+2^16*B)+D) D

theorem narrowCost_pos {F : ℝ} (hK : 1 ≤ K) (hF : 0 ≤ F)
    (hD : 0 < D) (hA : 0 < A) (n : ℕ) :
    0 < narrowCost K F D A n := by
  have := zero_lt_one.trans_le hK
  induction n with
  | zero => rw [narrowCost,Arc.upgrade]; positivity
  | succ n ih => rw [narrowCost,Arc.upgrade]; positivity

theorem narrow_climb {F : ℝ} {j : ℕ} (hK : 1 ≤ K) (hF : 0 ≤ F)
    (hD : 0 < D) (hA : 0 < A) (h : Arc.Lateral K)
    (ho : AdmissibleRecord W φ q m L B J a) (hmv : MovingProbes m)
    (hj : j < a.r.k) (hs : priorSafe a P j)
    (hi : i ≤ j) (htu : u ∈ a.r.arc i) (ht : t ∈ a.r.arc j) (hw : HalfSpan u t)
    (hn : 1 ≤ a.i.length)
    (hV : narrow a P u i u A)
    (hU : ∀ {k}, k ≤ j → ∀ {y : ℝ}, y ∈ a.r.arc k → HalfSpan u y →
        Real.exp y ≤ 1 ∧ 2*Real.pi*Real.exp y ≤ 1 ∧
        ∀ p, Arc.Entries (supply P) p (peeling u) (Real.exp u) (courseField a k y) D)
    (hJ : ∀ {k}, k < j → LowerSlot (supply P) (pulseField a k)
      (Real.exp (a.r.logPoint (k+1))) a.i.length F (1/32) 8) :
    narrow a P u j t (narrowCost K F D A (j-i)) := by
  have hstep {r} (hir : i ≤ r) (hr : r ≤ j)
      {x} (hx : x ∈ a.r.arc r) (hy : HalfSpan u x) :
      narrow a P u r x (narrowCost K F D A (r-i)) := by
    induction hir generalizing x with
    | refl =>
      obtain ⟨hb,hπ,hT⟩ := hU hr hx hy
      rw [Nat.sub_self,narrowCost]
      exact narrow_arc hK h ho hmv (hr.trans_lt hj) (fun k hk =>
        hs k (hk.trans_le hr)) htu hx le_rfl hy.1 hy hn hA hD hb hπ hV hT
    | @step r hir ih =>
      have hqr : priorSafe a P (r+1) := fun k hk => hs k (hk.trans_le hr)
      have hr' := hr.trans_lt hj
      have hu := htu.2.trans (a.r.logPoint_mono (Nat.succ_le_succ hir))
      have ht' := hy.sub hu hx.1
      have hprev := ih (Nat.le_of_succ_le hr) (a.r.arc_right r) ht'
      have hprice := narrowCost_pos hK hF hD hA (r-i)
      have hnext := narrow_jump ho hmv hr' hqr hn ht' hprice.le hD.le hF hprev
        (hJ hr) (hU hr (a.r.arc_left _) ht').2.2
      obtain ⟨hb,hπ,hT⟩ := hU hr hx hy
      rw [Nat.succ_sub hir,narrowCost]
      exact narrow_arc hK h ho hmv hr' hqr (a.r.arc_left _) hx hu hx.1 hy hn
        (by positivity) hD hb hπ hnext hT
  exact hstep hi le_rfl ht hw

end PointCut
end Critical.Shield.Method

