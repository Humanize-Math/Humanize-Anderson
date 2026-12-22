import Critical.HeatSchedule
import Critical.ReadoutError
import Critical.ReadoutLine
import Critical.ExtraLift

/-! Physical units at the auxiliary and final nodes. The same constants
control every interior cutoff n at a fixed comparison index i. -/
noncomputable section
namespace Critical.Readout
open Filter Topology MeasureTheory Finset FixedMass PAM4D
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

namespace Schedule
variable {c : ℝ} (s : Schedule c) (i : ℕ)

def scalar := (s.z i)^2/(s.d i)^2

theorem scalar_pos : 0 < s.scalar i := div_pos (sq_pos_of_pos (s.hz i)) (sq_pos_of_pos (s.hd i))

theorem small : (s.r i)^2*s.z i ≤ (s.d i)^2 := by
  have h := s.positive
  have h' := scale_pos i
  have hz : s.z i ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  exact (mul_le_of_le_one_right (sq_nonneg _) hz).trans (by linarith [s.sep i, sq_nonneg (s.r i)])

theorem scalar_eq : s.scalar i = Real.exp ((2*s.β-2*s.ι)*scale i) := by
  rw [scalar,z,d,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_sub]
  push_cast
  ring_nf

theorem ratio_eq : (s.d i)^2/s.z i = Real.exp ((s.ι-2*s.β)*scale i) := by
  rw [z,d,← Real.exp_nat_mul,← Real.exp_sub]
  push_cast
  ring_nf

theorem cap_eq : (s.d i)^2 = Real.exp ((-2*s.β)*scale i) := by
  rw [d,← Real.exp_nat_mul]
  push_cast
  ring_nf

end Schedule

namespace Rates
variable {c : ℝ} {s : Schedule c} (r : Rates s.budget) (i : ℕ)
def aux := r.B*((s.d i)^2/s.z i)
def final := r.B*(s.d i)^2
def liftCost := r.B*(s.d i)^4*Real.exp (-r.η*scale i)
def tolerance := r.B*Real.exp (-2*r.t*scale i)

theorem tolerance_nonneg : 0 ≤ r.tolerance i := mul_nonneg r.nonneg (Real.exp_pos _).le

theorem lift_eq : r.liftCost i = r.B*Real.exp ((-4*s.β-r.η)*scale i) := by
  rw [liftCost,Schedule.d,mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

variable {Ω : Type*} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}
  {Z : ℕ → Ω → Operator} {a : ℝ}

theorem estimates (q : DampedPair (s.data i) ν Z a) {bad : Set Ω}
    (hs : q.h = s.scalar i) (ha : q.auxBound = r.aux i)
    (hf : q.finalBound = r.final i) (ht : q.τ = r.liftCost i)
    (hp : (ν : Measure Ω).real bad ≤ r.B * Real.exp ((-r.t/2)*scale i)) :
    r.At i q bad (r.tolerance i) (r.aux i) := by
  have he : r.aux i = r.B * Real.exp ((s.ι-2*s.β)*scale i) := by rw [aux,s.ratio_eq]
  have hg : r.final i = r.B * Real.exp ((-2*s.β)*scale i) := by rw [final,s.cap_eq]
  refine ⟨s.contract i,(hs.trans (s.scalar_eq i)).le,?_,?_,(ht.trans (r.lift_eq i)).le,
    le_rfl,hp,he.le⟩
  · rw [ha,he]
    exact ⟨mul_nonneg r.nonneg (Real.exp_pos _).le,le_rfl⟩
  · rw [hf,hg]
    exact ⟨mul_nonneg r.nonneg (Real.exp_pos _).le,le_rfl⟩

end Rates
end Critical.Readout
