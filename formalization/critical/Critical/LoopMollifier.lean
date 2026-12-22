import Critical.LoopDilation
import FixedMass.QuadraticTightnessCovarianceLocalization

/-! A Fourier coefficient of the actual periodic smoothing test.
The periodized integral is unfolded before scaling. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 130000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {ε : ℝ} (k : Grid 4)

theorem wave_projection (ε : ℝ) (x : X) :
    (torusRealMollifier 1 (dilated m ε) (torusProjection4 1 x) : ℂ) *
      compactTorusCharacter 1 k (torusProjection4 1 x) =
        mollifierPeriodize 1 (wave m ε k) x := by
  rw [torusRealMollifier_cast,torusPeriodizedMollifier_projection,
    compactTorusCharacter_projection,mollifierPeriodize,mollifierPeriodize,← tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [wave,spatialCharacter_add,spatialCharacter_period one_ne_zero,mul_one]

theorem mollifier_integral (hε : 0 < ε) :
    (∫ y : UnitTorus, (torusRealMollifier 1 (dilated m ε) y : ℂ) *
      compactTorusCharacter 1 k y) = transform m (ε • periodicFrequency 1 k) := by
  have hr := mul_nonneg hε.le m.radius_nonneg
  have hs : ∀ x, ε*m.radius < ‖x‖ → dilated m ε x = 0 :=
    realMollifierDilation4_support hε m.support
  have hh := torusRealMollifier_measurable (L := 1) le_rfl hr (dilated_meas m ε) hs
  have hm : Measurable (fun y : UnitTorus => (torusRealMollifier 1 (dilated m ε) y : ℂ) *
      compactTorusCharacter 1 k y) := (Complex.continuous_ofReal.measurable.comp hh).mul
    (compactTorusCharacter_measurable 1 k)
  rw [← (torusProjection4_measurePreserving 1).map_eq,
    integral_map (torusProjection4_measurePreserving 1).measurable.aemeasurable
      hm.aestronglyMeasurable]
  change (∫ x in periodCell 1, (torusRealMollifier 1 (dilated m ε) (torusProjection4 1 x) : ℂ) *
    compactTorusCharacter 1 k (torusProjection4 1 x)) = _
  simp_rw [wave_projection]
  rw [← wave_integral m k hε]
  apply integral_mollifierPeriodize le_rfl hr _ (wave_int m k hε)
  intro x hx
  simp [wave,hs x hx]

theorem reverse_character (y : UnitTorus) :
    compactTorusCharacter 1 (0-k) (-y) = compactTorusCharacter 1 k y := by
  obtain ⟨x,rfl⟩ : ∃ x, torusProjection4 1 x = y := ⟨_,torusProjection4_representative 1 y⟩
  have hh : -(torusProjection4 1 x) = torusProjection4 1 (-x) := by
    funext j
    exact (AddCircle.coe_neg 1).symm
  rw [hh,compactTorusCharacter_projection,compactTorusCharacter_projection]
  simp [spatialCharacter,periodicFrequency,gridPoint]

end Critical.TwoLoop.Return
