import Critical.JointCellKernel

/-! Compatibility between fine-scale cell decompositions and the
coarse end, where one centered bounded observable suffices. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {N b z C D : ℝ} {k r : ℕ} {X Y : Z → ℝ}

omit [IsProbabilityMeasure μ] in
theorem CellsAt.raise (h : CellsAt μ N b z C k r X) (hn : 1 ≤ N) (hb : 0 < b)
    (hc : 0 ≤ C) (hcd : C ≤ D) : Nonempty (CellsAt μ N b z D k r X) := by
  have hh := Real.log_nonneg hn
  have hp := zero_lt_one.trans_le hn
  refine ⟨⟨h.colors,h.count.trans (by gcongr),h.size,h.cell,h.measurable,h.indep,h.pow,?_,
    h.w,fun i j => (h.weight i j).trans hcd,fun i => (h.quadratic i).trans hcd,?_⟩⟩
  · intro i j p
    have hs : 0 ≤ scalar C N k p := by unfold scalar; positivity
    exact (h.mom i j p).trans (pow_le_pow_left₀ hs (scalar_mono hn hcd _ _) _)
  · filter_upwards [h.localized] with ω hω
    exact hω.trans (by gcongr)

omit [IsProbabilityMeasure μ] in
theorem CellsAt.transfer (h : CellsAt μ N b z C k 0 X)
    (he : ∀ᵐ ω ∂μ, Y ω / (1 + |Real.log z|)^r = X ω) :
    Nonempty (CellsAt μ N b z C k r Y) := by
  refine ⟨⟨h.colors,h.count,h.size,h.cell,h.measurable,h.indep,h.pow,h.mom,
    h.w,h.weight,h.quadratic,?_⟩⟩
  filter_upwards [h.localized,he] with ω hω heq
  rw [heq]
  simpa only [pow_zero,div_one] using hω

theorem single_cell (hb : 0 < b) (hc : 1 ≤ C) (hw : (b^2)⁻¹ ≤ C)
    (hm : Measurable X) (hp : ∀ p : ℕ, 0 < p → Integrable (fun ω => |X ω|^p) μ ∧
      (∫ ω, |X ω|^p ∂μ) ≤ scalar C N k p ^ p)
    (he : ∀ᵐ ω ∂μ, Y ω / (1 + |Real.log z|)^r = centeredKernelStatistic μ X ω) :
    Nonempty (CellsAt μ N b z C k r Y) := by
  have hh (p : ℕ) : Integrable (fun ω => |X ω|^p) μ ∧
      (∫ ω, |X ω|^p ∂μ) ≤ scalar C N k p ^ p := by
    rcases Nat.eq_zero_or_pos p with rfl|hp'
    · simpa only [pow_zero,integral_const,measureReal_univ_eq_one,one_smul,le_refl,and_true] using
        (integrable_const (μ := μ) (1:ℝ))
    exact hp p hp'
  refine ⟨⟨1,?_,fun _ => 1,fun _ _ => X,fun _ _ => hm,fun _ =>
    ProbabilityTheory.iIndepFun.of_subsingleton,fun _ _ p => (hh p).1,
    fun _ _ p => (hh p).2,fun _ _ => (b^2)⁻¹,?_,?_,?_⟩⟩
  · rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (logMass_large b z))
  · intro i j
    rw [abs_of_pos (by positivity : 0 < (b^2)⁻¹)]
    exact hw
  · intro i
    rw [Fin.sum_univ_one,inv_pow,← pow_mul,show (2*2:ℕ) = 4 from rfl,
      mul_inv_cancel₀ (by positivity)]
    exact hc
  · filter_upwards [he] with ω hω
    rw [hω,Fin.sum_univ_one,Fin.sum_univ_one,mul_inv_cancel₀ (by positivity),one_mul,
      centeredKernelStatistic,sub_self,abs_zero]
    have := zero_lt_one.trans_le hc
    positivity

theorem zero_cell (μ : Measure Z) [IsProbabilityMeasure μ] {N z b C : ℝ} {k r : ℕ}
    (hb : 0 < b) (hc : 0 ≤ C) (h : ∀ ω, X ω = 0) : Nonempty (CellsAt μ N b z C k r X) := by
  refine ⟨⟨0,?_,fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩⟩
  · rw [Nat.cast_zero]
    positivity
  · filter_upwards with ω
    simp only [h,zero_div,Fin.sum_univ_zero,sub_zero,abs_zero]
    positivity

end PointCut
end Critical.Shield.Method
