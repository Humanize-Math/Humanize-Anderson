import Critical.AlarmWideMotion

/-! A mesh at exponent β/2 and the actual cutoff length reaches at
least the last radius of a mesh calibrated at N when M ≤ 2N. On every
earlier arc the two sequences of times agree exactly. Equal consecutive
terminal radii are allowed by the mesh convention. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal InnerProductSpace
local instance alarmHalfMeshInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000


def Seed.Plan.half {β : ℝ} (q : Seed.Plan β) : Seed.Plan (β/2) where
  beta := half_pos q.beta
  short := by linarith only [q.short]
  δ := q.δ
  pos := q.pos
  small := q.small
  g := q.g
  ratio := q.ratio
  step := q.step
  M := q.M
  amp := q.amp
  K := q.K
  p := q.p
  R := q.R
  kernel := q.kernel
  spread := q.spread

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ} {s : Mesh q.half.setup M τ}
  {i j : ℕ}

def Shield.Method.half (m : Method q.setup) : Method q.half.setup where
  D := m.D
  moment := m.moment
  width := m.width
  d := m.d
  probes := m.probes
  C := m.C
  size := m.size
  H := m.H
  pos := m.pos

def Shield.Alarm.Family.half (g : Family m) : Family m.half :=
  ⟨g.d,g.u,g.pos,g.probes⟩

namespace Shield.Method.Half
variable (r s) (hM : M ≤ 2*N)
include hM

theorem stop : r.t r.k ≤ s.t s.k := by
  rw [r.stop,s.stop,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hM q.beta.le]

theorem common (hi : i < r.k) : i ≤ s.k ∧ r.t i = s.t i := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,r.start.trans s.start.symm⟩
  | succ i ih =>
    obtain ⟨hi',he⟩ := ih (Nat.lt_of_succ_lt hi)
    have hu := (r.increasing hi.le le_rfl).trans (stop r s hM)
    have ht : r.t i < r.t (i+1) := by
      rw [← r.full i hi]
      exact lt_mul_of_one_lt_left (r.pos _) (lt_add_of_pos_right _ q.ratio)
    have hj : i < s.k := lt_of_le_of_ne hi' fun hx => by
      have hh : i = s.k := hx
      have he := he.trans (congrArg s.t hh)
      exact not_le_of_gt ht (hu.trans he.ge)
    refine ⟨hj,le_antisymm ?_ ?_⟩
    · rcases Nat.eq_or_lt_of_le hj with hj|hj
      · rw [show i+1 = s.k from hj] at hu ⊢; exact hu
      rw [← s.full i hj,← r.full i hi,he]
      exact le_rfl
    · have h := (s.step i hj).2
      rw [← r.full i hi,he]
      exact h

theorem tail (hi : i < r.k) : r.t (i+1) ≤ s.t (min (i+1) s.k) := by
  by_cases hj : i+1 < s.k
  · rw [min_eq_left hj.le,← s.full i hj,← (common r s hM hi).2]
    exact (r.step i hi).2
  rw [min_eq_right (not_lt.mp hj)]
  exact (r.increasing hi le_rfl).trans (stop r s hM)

theorem left (hi : i < r.k) : r.logPoint i = s.logPoint i := by
  obtain ⟨hl,he⟩ := common r s hM hi
  rw [Mesh.logPoint,Mesh.logPoint,min_eq_left hi.le,min_eq_left hl,he]

theorem previous (hi : i+1 < r.k) : r.arc i = s.arc i := by
  rw [Mesh.arc,Mesh.arc,left r s hM (Nat.lt_of_succ_lt hi),left r s hM hi]

theorem included (hi : i < r.k) : r.arc i ⊆ s.arc i := by
  rw [Mesh.arc,Mesh.arc,left r s hM hi]
  refine Set.Icc_subset_Icc le_rfl ?_
  rw [Mesh.logPoint,Mesh.logPoint,min_eq_left hi]
  exact Real.log_le_log (Real.sqrt_pos.mpr (r.pos _)) (Real.sqrt_le_sqrt (tail r s hM hi))

end Shield.Method.Half
end Critical

