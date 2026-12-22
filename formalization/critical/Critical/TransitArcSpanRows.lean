import Critical.ContactQuarterNear
import Critical.AlarmDiagonalTail

noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Shield Shield.Alarm
open Shield.Alarm.OffBall.Collar Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] {δ w B : ℝ} {G : KineticMatrix}


def spanVector (w : ℝ) {t : ℝ} (ht : 0 < t) (x : UnitTorus) :=
  ((w⁻¹^2:ℝ):ℂ) • physicalHeatVector ht x

theorem span_rows :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 →
      ∀ ht : 0 < w^2/512, LocalRows (spanVector w ht) w C γ := by
  obtain ⟨C,hC,h⟩ := exists_norm_weighted_restricted_physicalHeatVector_le_interval
    (β := 1/512) (by norm_num : (0:ℝ) < 1/512) (by norm_num : (0:ℝ) ≤ 1)
  refine ⟨C,2*1/3,hC,by norm_num,?_⟩
  intro w hw hu ht
  apply localRows_of_weight hw hu zero_lt_one
  intro x
  have hp := h hw ht hu (by linarith only [pow_le_one₀ hw.le hu (n:=2),ht])
    (by linarith) (by linarith) x Set.univ MeasurableSet.univ
  rw [restrictedTorusL2_univ] at hp
  rw [spanVector,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    radial,neg_neg]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ w⁻¹^2)).trans_eq ?_
  field_simp
  left
  ring

theorem span_vector_pair {t : ℝ} (ht : 0 < t) (hw : 0 < w) (T U : UnitTorusOperator)
    (x z : UnitTorus) :
    w^6*‖⟪spanVector w ht x,T (spanVector w ht z)⟫_ℂ -
      ⟪spanVector w ht x,U (spanVector w ht z)⟫_ℂ‖ =
    w^2*‖physicalHeatSmoothedKernel ht T (x,z)-physicalHeatSmoothedKernel ht U (x,z)‖ := by
  simp only [spanVector,map_smul,inner_smul_left,inner_smul_right,
    ← mul_sub,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  unfold physicalHeatSmoothedKernel
  field_simp
  ring

end Critical.Trajectory.FirstContact.Contact
