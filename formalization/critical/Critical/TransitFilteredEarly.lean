import Critical.TransitFilteredCore
import Critical.TransitSparseTransfer
import Critical.AnnulusEvenCap

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredEarlyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Tangent.Even
open scoped ENNReal
open Trajectory (direction)
open Tangent.Match
open Lifts (MatrixData)
local notation "μ" => (Measure.restrict ν₀ (h.safe i₀))

private theorem lower_order {U : Type} [NormedAddCommGroup U]
    {F : (ℕ → Ω) → U} {C : ℝ} (hf : Bound μ 128 F C) : Bound μ 32 F C := by
  refine ⟨hf.pos,hf.measured,?_⟩
  have hh : (μ) univ ≤ 1 :=
    ((Measure.restrict_le_self («μ»:=ν₀)) univ).trans (by simp)
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : ((32:ℕ):ℝ≥0∞) ≤ ((128:ℕ):ℝ≥0∞)) hf.measured).trans ?_
  exact (mul_le_of_le_one_right bot_le
    (ENNReal.rpow_le_one hh (by norm_num))).trans hf.upper

theorem filtered_of_block {D C t : ℝ} (hd : 0 ≤ D)
    {X : Tangent.Match.Velocity MatrixData} (hx : X.1 = 1)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (U : ℕ → (ℕ → Ω) → UnitTorusOperator)
    (hm : AEStronglyMeasurable (U (i₀)) μ)
    (he : r.blockNorm h t X (U (i₀)) ≤ ENNReal.ofReal D)
    (hs : Capped ν₀ 128 (r.blockRow h t X (U (i₀))) C) :
    let v := direction (reverseVelocity t w.2.1.2.1 X)
    let T z := sandwich (b₀) z v.2.1 (velocity h v U (i₀) z)
    FilteredCost μ (warm_pos (b₀).positive) T C (D/(b₀).S^3) := by
  intro v T
  have ht := (b₀).positive
  have hh : AEStronglyMeasurable T μ := r.terminal_meas h hw v hm
  have hl : Bound μ 128 T C := by
    refine Capped.bound ((hs.mono_measure Measure.restrict_le_self).major ?_) hh
    filter_upwards [r.blockRow_eq h hw hx (a:=t) (U:=U (i₀))] with z hz
    rw [hz,norm_neg]
    exact le_rfl
  refine ⟨lower_order h hl, by positivity, ?_⟩
  intro u
  have hf : Bound μ 128 (r.blockEntry h t X (U (i₀)) u) D :=
    ⟨hd,r.blockEntry_meas h hw hx hm u,(le_iSup _ u).trans he⟩
  have hg : AEStronglyMeasurable (fun z =>
      physicalHeatSmoothedKernel (warm_pos (b₀).positive) (T z) u) μ := by
    have hc : Continuous (fun V : UnitTorusOperator =>
        physicalHeatSmoothedKernel (warm_pos (b₀).positive) V u) := by
      unfold physicalHeatSmoothedKernel
      fun_prop
    exact hc.comp_aestronglyMeasurable hh
  have ht' : Bound μ 128 (fun z =>
      physicalHeatSmoothedKernel (warm_pos (b₀).positive) (T z) u) (D/(b₀).S^3) := by
    rw [div_eq_inv_mul D ((b₀).S^3)]
    refine hf.weighted (by positivity) hg ?_
    filter_upwards [r.blockRow_eq h hw hx (a:=t) (U:=U (i₀))] with z hz
    rw [blockEntry,hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (pow_nonneg ht.le _),inv_mul_cancel_left₀ (by positivity)]
    simp only [physicalHeatSmoothedKernel, ContinuousLinearMap.neg_apply,inner_neg_right,norm_neg]
    exact le_rfl
  exact (lower_order h ht').upper

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
