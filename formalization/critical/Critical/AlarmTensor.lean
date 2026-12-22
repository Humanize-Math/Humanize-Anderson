import Critical.AlarmCut
import FixedMass.PhysicalCoarseTestPairing
import FixedMass.PhysicalCoarsePrefixMGF
import FixedMass.ScreeningMultiplication

/-! Heat-tested entries of the actual mesoscopic field.  The
normalization is split evenly between the two vector arguments. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {β : ℝ} {s : Setup β} {m : Method s}
  {μ : Measure Z} {valid : Course Z m → Prop} {v : Visit μ valid}

namespace Visit

def vector (v : Visit μ valid) {t : ℝ} (ht : 0 < t) (f : C(UnitTorus, ℝ)) : UnitTorusL2 :=
  (((Real.sqrt v.time)⁻¹ : ℝ):ℂ) • torusFourierHeat t ht.le (unitCoarseTestL2 f)

namespace Retained
variable (r : v.Retained)

theorem measurable_effective (u : UnitTorusL2) : Measurable (fun z => r.effective z u) := by
  let d := v.p.pre r.k
  have he := measurable_operator_apply_random r.inverse
    (fun x => r.measurable.apply_continuousLinearMap x) (d.meas u)
  exact (d.meas u).neg.add (measurable_operator_apply_random d.V d.meas he)

theorem measurable_entry (f g : UnitTorusL2) : Measurable (r.entry f g) := by
  have h : Continuous (fun x : UnitTorusL2 => (⟪f,x⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  exact measurable_const.mul (h.measurable.comp (r.measurable_effective g))

theorem vector_entry {t : ℝ} (ht : 0 < t) (f g : C(UnitTorus,ℝ)) (z : Z) :
    r.entry (v.vector ht f) (v.vector ht g) z =
    (⟪torusFourierHeat t ht.le (unitCoarseTestL2 f),
      r.effective z (torusFourierHeat t ht.le (unitCoarseTestL2 g))⟫_ℂ).re := by
  have hv : 0 < v.time := v.p.r.pos _
  have hx : v.time * ((Real.sqrt v.time)⁻¹ * (Real.sqrt v.time)⁻¹) = 1 := by
    rw [← sq,inv_pow,Real.sq_sqrt hv.le,mul_inv_cancel₀ hv.ne']
  simp only [entry,vector,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  rw [← mul_assoc ((Real.sqrt v.time)⁻¹) _ _,← mul_assoc,hx,one_mul]

theorem inverse_norm (z : Z) : ‖r.inverse z‖ ≤ v.cut/(10*s.δ) := by
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  have hc : Coercive (Local.op v.p.a ((v.p.pre r.k).A z) v.cut) (v.cut/(10*s.δ)) 0 := by
    intro u
    rw [zero_mul,add_zero]
    have hh := (r.stage z).lower u
    rw [level_eq,Screen.mass] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ v.positive] at hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [hh]
  simpa only [abs_of_pos (div_pos v.positive hd),abs_zero,add_zero]
    using hc.estimate (r.stage z).eqn

theorem effective_norm {B : ℝ} (hb : 0 ≤ B) (z : Z) (hz : ‖(v.p.pre r.k).V z‖ ≤ B) :
    ‖r.effective z‖ ≤ B + B*(v.cut/(10*s.δ))*B := by
  have hd := div_nonneg v.positive.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) s.pos.le)
  unfold effective
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hz)
    ((norm_mul_le _ _).trans ?_))
  exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hz (r.inverse_norm z)
    (norm_nonneg _) hb)) hz (norm_nonneg _) (mul_nonneg hb hd)

theorem integrable_entry [IsFiniteMeasure μ] {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ᵐ z ∂μ, ‖(v.p.pre r.k).V z‖ ≤ B)
    (f g : UnitTorusL2) : Integrable (r.entry f g) μ := by
  let A := B+B*(v.cut/(10*s.δ))*B
  refine (integrable_const (v.time*(‖f‖*(A*‖g‖)))).mono' (r.measurable_entry f g).aestronglyMeasurable ?_
  filter_upwards [hu] with z hz
  have ht : 0 < v.time := v.p.r.pos _
  rw [entry,norm_mul,Real.norm_of_nonneg ht.le,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((r.effective z).le_opNorm g).trans (mul_le_mul_of_nonneg_right
        (r.effective_norm hb z hz) (norm_nonneg _))) (norm_nonneg _)))) ht.le

theorem tensor [IsFiniteMeasure μ] {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ᵐ z ∂μ, ‖(v.p.pre r.k).V z‖ ≤ B)
    {t : ℝ} (ht : 0 < t) {I : Type*} [Fintype I] (a : I → ℝ)
    (f g : I → C(UnitTorus,ℝ)) :
    (fun z => ∑ i, a i * r.centered (v.vector ht (f i)) (v.vector ht (g i)) z) =
    centeredKernelStatistic μ (physicalFullKernelCellPairing ht r.effective
      (physicalCoarseTensorTest a f g) Set.univ) := by
  let X i := r.entry (v.vector ht (f i)) (v.vector ht (g i))
  have he : physicalFullKernelCellPairing ht r.effective (physicalCoarseTensorTest a f g) Set.univ =
      fun z => ∑ i, a i * X i z := by
    funext z
    rw [physicalFullKernelCellPairing_tensorTest_eq_heatPair]
    exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·) (r.vector_entry ht (f i) (g i) z).symm
  rw [he]
  funext z
  exact (centeredKernelStatistic_weighted_finset_sum Finset.univ a X
    (fun _ _ => r.integrable_entry hb hu _ _) z).symm

end Retained
end Visit
end Critical.Shield.Alarm

