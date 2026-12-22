import Critical.TangentFlowPulseStep
import Critical.RollingFirst

/-! The number of insertion sites between two fixed-ratio heat times
is bounded uniformly in the initial cutoff, including a shortened last step. -/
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


private theorem fixed_power {N τ : ℝ} (r : Mesh q.setup N τ)
    (j d : ℕ) (hj : j+d < r.k) :
    r.t (j+d) = (1+q.setup.g)^d*r.t j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,← r.full (j+d) hj,ih (by omega),pow_succ',mul_assoc]

private theorem at_clock {N τ : ℝ} (r : Mesh q.setup N τ)
    {j : ℕ} (hj : j ≤ r.k) :
    radiusTime (r.logPoint j) = r.t j := by
  rw [radiusTime,Mesh.logPoint,min_eq_left hj,
    Real.exp_log (Real.sqrt_pos.mpr (r.pos _)),Real.sq_sqrt (r.pos j).le]

theorem half_count (q : Plan β) :
    ∃ n : ℕ, ∀ {N τ : ℝ} (r : Mesh q.setup N τ) {u t : ℝ} {j : ℕ},
      r.logPoint 0 ≤ u → HalfSpan u t → j < r.k → t ∈ r.arc j →
      r.firstFace u ≤ j ∧ u ∈ r.arc (r.firstFace u) ∧ j - r.firstFace u ≤ n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2:ℝ)
    (show 1 < 1+q.setup.g from lt_add_of_pos_right _ q.setup.ratio)
  refine ⟨n,?_⟩
  intro N τ r u t j h₀ hu hj ht
  have hi := r.first_le (j:=j) (hu.1.trans ht.2)
  have he := (r.first_spec h₀ (hu.1.trans (ht.2.trans (r.log_terminal _)))).2
  refine ⟨hi,he,?_⟩
  by_contra! h
  have h₁ : r.firstFace u+1+n ≤ j := by omega
  have h₂ : radiusTime u ≤ r.t (r.firstFace u+1) := by
    rw [← at_clock r (hi.trans_lt hj)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr he.2) _
  have h₃ : r.t j ≤ radiusTime t := by
    rw [← at_clock r hj.le]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.1) _
  have h₄ := (r.increasing h₁ hj.le).trans (h₃.trans hu.2)
  rw [fixed_power r _ _ (h₁.trans_lt hj)] at h₄
  exact (not_lt.mpr h₄) ((mul_le_mul_of_nonneg_left h₂ zero_le_two).trans_lt
    (mul_lt_mul_of_pos_right hn (r.pos _)))

end PointCut
end Critical.Shield.Method

