import Critical.TransitJointPair
import Critical.TransitGatePairAdjustment

/-! A single correction at the high record supplies both crossed
readings. On the lower record the matched reading is exact. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitJointAlignedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A : ℝ}



def LowError (p : ℕ → Record.Box) (j : ℕ) : Prop :=
  let w := q.point (j+1) (p (j+1))
  let G := q.physicalMean φ W d B s m (q.radialChoice d B s) j
  |q.localMean φ W d B s m j (p j) - G w.i w.G w.c| ≤
    Real.exp (-(8*(2*q.massRate))*scale j)/4

variable {q φ W d B s m} {p z : ℕ → Record.Box} {j : ℕ}

theorem PairAdjustment.aligned {w y : Record.Box}
    (h : q.PairAdjustment φ W d B s m J A j w y)
    (hseg : q.EndSegments φ W d B s m J A j)
    (hN : 1 ≤ scale j) (hη : 0 < q.η)
    (hc : q.ShortClock (q.point (j+1) y)) :
    let k := j+1
    let x := q.align φ W d B s m k w y
    let w' := q.point k w
    let y' := q.point k y
    let F (l : ℕ) := q.physicalMean φ W d B s m (q.radialChoice d B s) l
    |x| ≤ q.L*Real.exp (2*scale k) ∧
    F k y'.i y'.G x = q.localMean φ W d B s m k w ∧
    q.SafeMasses φ W d B s m J A y' k (uIoo x y'.c) ∧
    q.SafeMasses φ W d B s m J A y' j (uIoo x y'.c) ∧
    |F j w'.i w'.G w'.c - F j y'.i y'.G x| ≤ Real.exp (-(8*(2*q.massRate))*scale j)/2 := by
  intro k x w' y' F
  obtain ⟨a,ha,hs,he,h₁,h₂,hgap⟩ := h
  have hn := scale_pos (j+1)
  have hk := hseg (j+1) (Nat.le_succ j) y' le_rfl (by linarith only [hn]) a ha hc h₁
  have hα : 1/4*scale j^(-q.η) ≤ 1/2 := by
    linarith only [Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hη.le)]
  have he' : x = a := q.align_segment φ W d B s m hs ha he hk hα
  rw [he']
  exact ⟨ha,he,h₁,h₂,hgap⟩

theorem PairAdjustment.equal_reading
    (h : q.PairAdjustment φ W d B s m J A j (p (j+1)) (z (j+1)))
    (hseg : q.EndSegments φ W d B s m J A j)
    (hN : 1 ≤ scale j) (hη : 0 < q.η)
    (hc : q.ShortClock (q.point (j+1) (z (j+1)))) (i : ℕ) :
    q.IntervalTest φ W d B s m J A (q.align φ W d B s m) p z (j+1) (j+1) i := by
  obtain ⟨hx,he,hs,_⟩ := h.aligned hseg hN hη hc
  refine ⟨hx,hs,?_,?_⟩
  · dsimp only at he
    rw [he,sub_self,abs_zero]
    exact (Real.exp_pos _).le
  change |q.localMean φ W d B s m (j+1) (z (j+1)) -
    q.localMean φ W d B s m (j+1) (z (j+1))| ≤ _
  rw [sub_self,abs_zero]
  exact (Real.exp_pos _).le

theorem PairAdjustment.lower_reading
    (h : q.PairAdjustment φ W d B s m J A j (p (j+1)) (z (j+1)))
    (hseg : q.EndSegments φ W d B s m J A j)
    (hN : 1 ≤ scale j) (hη : 0 < q.η)
    (hc : q.ShortClock (q.point (j+1) (z (j+1))))
    (hp : q.LowError φ W d B s m p j) (hz : q.LowError φ W d B s m z j) :
    q.IntervalTest φ W d B s m J A (q.align φ W d B s m) p z (j+1) j j := by
  obtain ⟨hx,_,_,hs,hgap⟩ := h.aligned hseg hN hη hc
  refine ⟨hx,hs,?_,?_⟩
  · exact (abs_sub_le _ _ _).trans ((add_le_add hp hgap).trans
      (by linarith only [Real.exp_pos (-(8*(2*q.massRate))*scale j)]))
  exact hz.trans (div_le_self (Real.exp_pos _).le (by norm_num))

end Critical.Trajectory.Chart
