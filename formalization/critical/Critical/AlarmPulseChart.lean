import Critical.AlarmRays
import Critical.MaskProbeScores
import FixedMass.RareTightHeat

/-! Compactness of the moving smooth probes. Before Gaussian
smoothing the translated periodization of the pulse has exactly
bounded support in observation units. Thus weak compactness there
gives strong convergence after applying the heat operator. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 960000

namespace PulseLimit
variable (v : Pulse) {w : ℝ} (hw : 0 < w) (y : UnitTorus)

def input := torusTranslationIsometry y (v.periodized hw)

theorem real : unitTorusL2Conjugation (input v hw y) = input v hw y := by
  apply shift_real
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (v.periodized hw),v.periodized_coe hw] with x hx hy
  rw [hx,hy,Complex.conj_ofReal]

theorem fixed_real (w : ℝ) : unitTorusL2Conjugation (v.fixed w y) = v.fixed w y := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (v.fixed w y),v.fixed_real w y] with x hx hy
  rw [hx,Complex.conj_eq_iff_im.mpr hy]

theorem supported (hy : dist y 0 ≤ 2*w) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ Metric.closedBall 0 (w*(v.δ+2)) →
      input v hw y x = 0 := by
  have hm : MeasurePreserving (fun z : UnitTorus => z-y) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-y))
  filter_upwards [torusTranslationIsometry_coe y (v.periodized hw),
    hm.quasiMeasurePreserving.ae (v.periodized_coe hw)] with x hx hx'
  intro h
  have ht (k : Grid 4) :
      v.scaled w (torusRepresentative4 1 (x-y) + gridPoint 1 k) = 0 := by
    apply v.scaled_support hw
    let z := torusRepresentative4 1 (x-y) + gridPoint 1 k
    have hz : torusProjection4 1 z = x-y := by
      rw [show z = torusRepresentative4 1 (x-y) + gridPoint 1 k from rfl,torusProjection4_add_grid,
        torusProjection4_representative]
    have hb : dist x y ≤ ‖z‖ := by
      rw [dist_eq_norm,← hz,pi_norm_le_iff_of_nonempty]
      intro i
      exact (QuotientAddGroup.norm_mk_le_norm :
        ‖(z i : AddCircle (1:ℝ))‖ ≤ ‖z i‖).trans (norm_le_pi_norm z i)
    refine lt_of_lt_of_le ?_ hb
    rw [Metric.mem_closedBall] at h
    linarith only [h,dist_triangle x y 0,hy]
  rw [input,hx,hx']
  change ((∑' k : Grid 4,
    (v.scaled w (torusRepresentative4 1 (x-y) + gridPoint 1 k) : ℂ)).re:ℂ) = 0
  simp [ht]

theorem tail (hy : dist y 0 ≤ 2*w) [Fact (0 < w⁻¹)] :
    (∫ x in (Metric.closedBall 0 (v.δ+2))ᶜ, (rareCenteredUnitRealification w⁻¹ (input v hw y) x)^2)
      ≤ 0 := by
  let u := input v hw y
  let F := (Metric.closedBall (0 : UnitTorus) ((w⁻¹)⁻¹*(v.δ+2)))ᶜ
  have hF : MeasurableSet F := Metric.isClosed_closedBall.measurableSet.compl
  have h₀ : restrictedTorusL2 F hF u = 0 := by
    have hc : ⇑(restrictedTorusL2 F hF u) =ᵐ[(volume : Measure UnitTorus)]
        F.indicator u := MemLp.coeFn_toLp _
    apply Lp.ext
    filter_upwards [hc,supported v hw y hy,Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)]
      with x hx hhy hx'
    rw [hx,hx']
    by_cases hz : x ∈ F
    · exact (Set.indicator_of_mem hz _).trans (hhy (by simpa only [F,inv_inv] using hz))
    · exact Set.indicator_of_not_mem hz _
  have hb := rareCentered_rescaling_tail_le w⁻¹ 1 u (v.δ+2)
  simp only [Complex.ofReal_one,one_smul] at hb
  refine hb.trans_eq ?_
  change 1^2 * ‖restrictedTorusL2 F hF u‖^2 = (0:ℝ)
  rw [h₀,norm_zero]
  norm_num

theorem heat [Fact (0 < w⁻¹)] :
    centeredTorusOperator (rareTorusRealHeat (L := w⁻¹) v.γ v.time.le)
      (rareCenteredUnitRealification w⁻¹ (input v hw y)) =
    rareCenteredUnitRealification w⁻¹ (torusTranslationIsometry y (v.raw w)) := by
  have hc : torusFourierHeat (v.γ*w^2) (mul_nonneg v.time.le (sq_nonneg _))
      (input v hw y) = torusTranslationIsometry y (v.raw w) := by
    rw [Pulse.raw,dif_pos hw,input]
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [torusFourierHeat_repr,Stay.repr_shift,Stay.repr_shift,torusFourierHeat_repr,mul_assoc]
  have hr := rareTorusHeat_rescale w⁻¹ (mul_nonneg v.time.le (sq_nonneg w)) (input v hw y)
  rw [hc] at hr
  have hm : (w⁻¹)^2*(v.γ*w^2) = v.γ := by field_simp
  have hs : torusFourierHeat (L := w⁻¹) v.γ v.time.le
        (rareTorusRescaling w⁻¹ (input v hw y)) =
      rareTorusRescaling w⁻¹ (torusTranslationIsometry y (v.raw w)) := by
    simpa only [hm] using hr
  change rareCenteredRealize (torusFourierHeat (L := w⁻¹) v.γ v.time.le) _ = _
  rw [rareCenteredUnitRealification_apply_realize _ _ _ (real v hw y),hs]
  rfl

theorem fixed (z : UnitTorus) [Fact (0 < w⁻¹)] :
    chart z w⁻¹ (v.fixed w y) =
      ‖v.euclidean v.γ‖⁻¹ • (centeredTorusOperator (rareTorusRealHeat (L := w⁻¹) v.γ v.time.le)
      (rareCenteredUnitRealification w⁻¹ (input v hw (y-z)))) := by
  rw [chart_apply,← Pulse.fixed_translate,← sub_eq_add_neg,heat,Pulse.fixed,map_smul]
  exact map_smul (rareCenteredUnitRealification w⁻¹) _ _

end PulseLimit
end Critical.Shield.Alarm

