import Critical.TransitArcSourceFee
import Critical.TransitArcSourceModes
import Critical.ShortAnchorPrefix

/-! Uniform control of the nonconstant projected means using only the preceding low orders. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}


/-- Both one-sided values at a mesh node can be tested, including
the incoming arc with the observation at its right endpoint. -/
theorem low_contains (r : b.Retained) (hj : j < b.p.r.k)
    (ht : t ∈ b.p.r.arc j) (hcut : radiusTime t ≤ b.cut) :
    j ≤ r.k ∧ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := by
  have hh : b.p.r.t j ≤ radiusTime t := by
    have hl := ht.1
    rw [Mesh.logPoint,min_eq_left hj.le,Real.log_le_iff_le_exp
      (Real.sqrt_pos.mpr (b.p.r.pos j))] at hl
    exact (Real.sqrt_le_iff.mp hl).2
  have h : j ≤ r.k := by
    by_contra! h
    exact (not_lt_of_ge (((b.p.r.increasing h hj.le).trans hh).trans hcut)) r.next
  refine ⟨h,?_⟩
  rw [Visit.Retained.logRadius,if_pos h,Visit.Retained.logRadius]
  have hl := ht.1
  have hu := ht.2
  rw [Mesh.logPoint,min_eq_left hj.le] at hl
  rw [Mesh.logPoint,min_eq_left hj] at hu
  refine ⟨hl,?_⟩
  split
  · exact hu
  rw [Real.le_log_iff_exp_le (Real.sqrt_pos.mpr b.positive)]
  exact Real.le_sqrt_of_sq_le hcut

theorem recover_size {N : ℝ} (hn : 0 < N) :
    (N^(1/16:ℝ))^12 = Tangent.Origin.root N^75 := by
  rw [Tangent.Origin.root,← Real.rpow_mul_natCast hn.le,← Real.rpow_mul_natCast hn.le]
  norm_num

end Critical.Shield.Method
