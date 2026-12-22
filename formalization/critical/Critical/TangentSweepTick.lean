import Critical.TransitFineRoot
import Critical.TangentSweepBill

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepTickInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Sparse Tangent.Even Slice
open scoped ENNReal
namespace Room
variable (h : s.Room w) {x : ℝ} (p : s.Shot x) (v : Input)
    (V : ℕ → (ℕ → Ω) → UnitTorusOperator)
local notation "c₀" => h.contact p.bound p.arc
local notation "i₀" => s.grid.firstFace x
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "μ" => (Measure.restrict ν₀ (h.safe i₀))
local notation "K₀" => (1+6/β)^2

include h p in
private theorem sweep_face (hi : i₀ < s.grid.k) :
    (c₀).S ≤ s.grid.t (i₀+1) := by
  calc
    _ ≤ RealAxis.HeatSymbol.time (-s.grid.logPoint (i₀+1)) := by
      change RealAxis.HeatSymbol.time (-x) ≤ _
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr p.arc.2) _
    _ = _ := by rw [s.grid.logPoint_time,min_eq_left hi]


theorem sweep_tick (hi : i₀ < s.grid.k) (ha : 40000 ≤ A)
    (hc : s.Account (Real.exp (2*A))) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hw : Bound μ 32 (V i₀) (2*Slice.raw m A))
    (hm : AEStronglyMeasurable (fun z => sandwich (c₀) z v.2.1 (V i₀ z)) μ)
    (hf : FineEntries s w h x (fun z => sandwich (c₀) z v.2.1 (V i₀ z))) :
    Bound μ 32 (h.sweepStart hi v V) (sweepBudget m A) := by
  refine h.sweep_bill hi v V hc hA hv hw ?_
  have hw' := h.sweep_window hi v V (by decide) hc hA hv hw
  have ht := filtered_energy (P:=Seed.product P) (fineTime_pos s x) hm
    (by positivity : 0 ≤ Real.exp (-A/6)/4) hf
  have hu : Continuous (fun X => ‖smoothCell (stamp_pos s i₀) X‖) := by
    unfold smoothCell
    fun_prop
  refine ht.weighted (sq_nonneg (1+6/β)) (hu.comp_aestronglyMeasurable hw'.measured)
    (.of_forall fun z => ?_)
  have hh := sweep_face h p hi
  have he : Shot.Sparse.fineTime A x ≤ stamp s i₀ := by
    rw [Shot.Sparse.fineTime,stamp,← p.contact_exp h]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh (by norm_num)) (sq_nonneg _)
  have hc : s.grid.t (i₀+1) ≤ 2*(c₀).S := (Slice.growth s hi).trans
    (mul_le_mul_of_nonneg_left (s.grid.onArc p.bound p.arc).before (by norm_num))
  have hs := same_stage (h.faceContact hi) (c₀) z
    (ht:=fineTime_pos s x) (hu:=stamp_pos s i₀) rfl
    (by rwa [h.face_time hi]) (by rwa [h.face_time hi]) (fineTime_le p h ha) he v.2.1 (V i₀ z)

  rw [Real.norm_of_nonneg (norm_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_comm]
  exact hs

end Room
end Gauge
end Critical.Shield.Method.Vary
