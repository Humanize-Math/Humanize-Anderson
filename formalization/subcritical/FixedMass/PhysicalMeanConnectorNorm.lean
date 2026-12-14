import FixedMass.PhysicalHeatConnector
import FixedMass.CumulantWeightedTransport
import FixedMass.PhysicalRoughWeight

/-! Weighted mass of the actual residual heat connector, viewed as a
one-coordinate relative kernel. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_physicalMeanConnector_weightedL1_le {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m r : ℝ}, 0 ≤ m → 0 < r → r ≤ 1 →
      uvWeightedL1 volume (uvScaledExteriorWeight r 8)
        (fun z : Fin 1 → UnitTorus ↦ physicalResidualConnector m α (r^2) (z 0)) ≤ C*r^2 := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_bound hα hα' 8
  refine ⟨C,hC,?_⟩
  intro m r hm hr hr₁
  let Z := Fin 1 → UnitTorus
  let e := MeasurableEquiv.funUnique (Fin 1) UnitTorus
  have he : MeasurePreserving e volume volume := measurePreserving_funUnique volume (Fin 1)
  let K := physicalResidualConnector m α (r^2)
  let w := uvScaledExteriorWeight (n := 1) (L := 1) r 8
  have hW (z : Z) : ENNReal.ofReal (w z) ≤ compactTorusHeatWeight 1 r 8 (e z) := by
    have h₀ : w z ≤ uvScaledRelativeWeight r 8 (z 0) := by
      simpa only [w,Fin.prod_univ_one,sub_zero,uvScaledRelativeWeight,dist_self,zero_div,add_zero,one_pow,one_mul]
        using uvScaledExteriorWeight_star_le hr 8 z 0
    exact (ENNReal.ofReal_le_ofReal h₀).trans (uvScaledRelativeWeight_le_compactTorusHeatWeight hr 8 (z 0))
  have hw (z : Z) : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos (by linarith) (sq_pos_of_pos hr))))
  have hI : Integrable (fun z : Z ↦ w z*‖K (z 0)‖) :=
    ((uvScaledExteriorWeight_continuous r 8 1).mul (hK.norm.comp (continuous_apply 0))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg _))).mp
  change ENNReal.ofReal (∫ z : Z,w z*‖K (z 0)‖) ≤ ENNReal.ofReal (C*r^2)
  rw [ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun z ↦ mul_nonneg (hw z) (norm_nonneg _))]
  have hm' : Measurable (fun x : UnitTorus ↦ compactTorusHeatWeight 1 r 8 x*‖K x‖ₑ) :=
    (compactTorusHeatWeight_measurable 1 r 8).mul hK.measurable.enorm
  calc
    _ ≤ ∫⁻ z : Z,compactTorusHeatWeight 1 r 8 (e z)*‖K (e z)‖ₑ := lintegral_mono fun z ↦ by
      rw [ENNReal.ofReal_mul (hw z),ofReal_norm_eq_enorm]
      exact mul_le_mul_right' (hW z) _
    _ = ∫⁻ x : UnitTorus,compactTorusHeatWeight 1 r 8 x*‖K x‖ₑ := he.lintegral_comp hm'
    _ ≤ _ := (h hm hr hr₁).2

end FixedMass
