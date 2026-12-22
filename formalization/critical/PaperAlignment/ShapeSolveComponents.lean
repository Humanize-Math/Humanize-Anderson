import PaperAlignment.ShapeSolvePaid

/-! A restart paid on the later event. The same incoming potential may be
evaluated on either side, with the jump an exact difference of two upper samples. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open Radii TwoLoop.Return.Difference
open Lifts (MatrixData)
open scoped ENNReal FixedMass
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {N A C θ g H a b : ℝ} {j : ℕ}
local notation "Bloc" => Velocity MatrixData
local notation "PT" => UnitTorus × UnitTorus
local notation "rad" => Tangent.Radii.radius N A θ
local notation "last" => Tangent.Radii.count N A θ

namespace Sensor
variable (d : Sensor μ N A θ) {v : Bloc}

open Trajectory.FirstContact RealAxis
open Shield.Method.Vary.Gauge.Shot (sandwich)
open Shield.Method.Vary.Gauge.Board (PointRoom)
local notation "Op" => UnitTorusOperator

variable {d}
namespace Pair
variable (p : d.Pair v j)
local notation "μ₀" => d.law (j+1)

def fromBelow (z : Ω) := sandwich p.top z p.tangent (p.incoming z)
def oldAtTop (x : PT) (z : Ω) := Reading.report p.top.positive (p.fromBelow z) x
def carried (x : PT) (z : Ω) := Reading.report p.top.positive
    (Reading.carry p.top p.low (p.past z)) x

theorem same_input (x : PT) :
    p.drift x = p.oldAtTop x - p.carried x ∧
    p.jump x = p.oldAtTop x - d.sample (j+1) v x := by
  have he : p.top.b.ref.D = p.low.b.ref.D :=
    p.top.principal.trans ((congrArg HeatSymbol.D p.same).trans p.low.principal.symm)
  have heq (z : Ω) : p.oldAtTop x z = p.carried x z + p.drift x z := by
    have hh := Reading.entry_restart p.top p.low z he p.same p.tangent
      (p.incoming z) (p.incoming z) x
    simpa only [sub_self,Reading.jump,ContinuousLinearMap.zero_apply,inner_zero_right,
      mul_zero,sub_zero] using hh
  constructor
  · funext z
    rw [Pi.sub_apply,heq]
    abel
  · funext z
    rw [Pi.sub_apply,heq,p.sample,Reading.entry_restart p.top p.low z he p.same]
    unfold carried drift past jump
    abel

theorem report_mem {Y : Ω → Op} {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (x : PT)
    (hy : MemLp Y 128 μ) : MemLp (fun z => Reading.report ht (Y z) x) 128 μ := by
  obtain ⟨K,_,hk⟩ := Reading.report_bound
  have hf : Continuous (fun T => Reading.report ht T x) := by
    unfold Reading.report physicalHeatSmoothedKernel
    fun_prop
  exact (hy.norm.const_mul (K*t)).mono' (hf.comp_aestronglyMeasurable hy.1)
    (.of_forall fun z => hk ht hu _ x)

theorem carry_mem {Y : Ω → Op} (hy : MemLp Y 128 μ₀) :
    MemLp (fun z => Reading.carry p.top p.low (Y z)) 128 μ₀ := by
  let L := Reading.bridge p.top p.low
  have he : MemLp (fun z => L * Y z * L) 128 μ₀ := by
    refine ((hy.norm.const_mul ‖L‖).norm.const_mul ‖L‖).mono'
      ((aestronglyMeasurable_const.mul hy.1).mul aestronglyMeasurable_const)
      (.of_forall fun z => ?_)
    change ‖L * Y z * L‖ ≤ ‖L‖ * ‖‖L‖ * ‖Y z‖‖
    refine (norm_mul_le _ _).trans ?_
    rw [mul_comm ‖L‖,Real.norm_of_nonneg (mul_nonneg (norm_nonneg L) (norm_nonneg (Y z)))]
    exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
  exact he.const_smul (((p.low.base / p.top.base)^2:ℝ):ℂ)

structure Admissible : Prop where
  free : ∀ x, MemLp (p.moved x) 128 μ₀
  green : ∀ x, MemLp (p.drift x) 128 μ₀
  insertion : ∀ x, MemLp (p.jump x) 128 μ₀

theorem admissible [IsFiniteMeasure μ₀] (hj : j < last)
    (ha : MemLp p.past 128 μ₀) (hb : MemLp p.fromBelow 128 μ₀)
    (hc : MemLp (fun z => sandwich p.top z p.tangent (p.insertion z)) 128 μ₀) :
    p.Admissible := by
  have ht : p.top.S ≤ 1 := p.upper.trans_le (d.short _ hj)
  refine ⟨fun x => report_mem p.top.positive ht x (p.carry_mem
    (ha.sub (memLp_const (Reading.projected (d.expected j v))))),?_,?_⟩
  · intro x
    rw [(p.same_input x).1]
    exact (report_mem p.top.positive ht x hb).sub
      (report_mem p.top.positive ht x (p.carry_mem ha))
  · intro x
    rw [(p.same_input x).2,funext (p.sample x)]
    exact (report_mem p.top.positive ht x hb).sub (report_mem p.top.positive ht x hc)

end Pair
end Sensor
end Critical.Tangent.Match.ShapeSolve
end
