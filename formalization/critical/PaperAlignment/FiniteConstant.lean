import PaperAlignment.FiniteTrace
import PaperAlignment.FiniteSplit
import PaperAlignment.FiniteFourierOrigin

/-! The finite part without normalization and its isotropic specialization. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 650000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

variable (m : UnitTorusMollifier) {T t : ℝ} {Q : Entries}

def constantTerm (m : UnitTorusMollifier) (Q : Entries) :=
  regular m Q + lead Q * (1-Real.log 2)

theorem constant_smooth : ContDiffOn ℝ ∞ (constantTerm m) interior :=
  ((regular_smooth m).mono interior_cube).add (lead_smooth.mul contDiffOn_const)

theorem split (hT : 1 ≤ T) (hQ : Q ∈ interior) :
    clipped m T Q - lead Q * Real.log T = constantTerm m Q + tail m T Q := by
  have hh := interior_cube hQ
  rw [cutoff_time m hT hh,tail_time m hT hh,constantTerm,regular,
    (low_time m le_rfl hh).2,(high_time m le_rfl hh).2]
  rw [time_split hT (low_time m (by linarith : 1 ≤ 2*T) hh).1 (high_time m le_rfl hh).1
    (fun _ ht => trace_pair m hQ ht)]
  ring

theorem limit (hQ : Q ∈ interior) :
    Tendsto (fun T => clipped m T Q - lead Q * Real.log T) atTop (𝓝 (constantTerm m Q)) := by
  obtain ⟨C,hC,h⟩ := tail_derivatives m
  have hb : Tendsto (fun T : ℝ => loss 0*C/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop (1:ℝ),hb.eventually (gt_mem_nhds he)] with T hT hn
  rw [split m hT hQ,dist_eq_norm,add_sub_cancel_left]
  simpa only [norm_iteratedFDeriv_zero] using ((h T hT 0 Q (interior_cube hQ)).trans_lt hn)

theorem lead_origin : lead origin = Real.pi^2 := by
  have he : tensor origin = 1 := tensor_eq (fun i j => by simp [origin,Matrix.one_apply,eq_comm])
  rw [lead,he,Matrix.det_one,Real.sqrt_one,div_one]

theorem constant_origin : constantTerm m origin = Real.pi^2 * profilePart m := by
  have hh := limit m origin_mem
  simp_rw [lead_origin] at hh
  exact tendsto_nhds_unique hh (clipped_origin_limit m)

end Critical.TwoLoop.Return.FinitePart
