import Critical.AlarmPulseSelect
import FixedMass.PhysicalKernelCellPairing

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance spatialFourthProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000

namespace PulseLimit
variable (v : Pulse)

local notation "μ" => (volume : Measure UnitTorus)

private theorem raw_size :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ᵐ x ∂μ, ‖v.raw w x‖ ≤ B/w^2 := by
  obtain ⟨C,hC,h⟩ := exists_physicalHeatVector_norm_le_inverse
  let D := Real.sqrt (∫ x, v.p x ^2)
  have he : 0 ≤ D := Real.sqrt_nonneg _
  have hg := v.time
  refine ⟨C*v.γ⁻¹*D,by positivity,?_⟩
  have hw : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
  have hd : Tendsto (fun w : ℝ => w*v.δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using hw.mul_const v.δ
  have ht : Tendsto (fun w : ℝ => v.γ*w^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hw.pow 2).const_mul v.γ
  filter_upwards [self_mem_nhdsWithin, hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    ht.eventually (gt_mem_nhds zero_lt_one)] with w hw hr ht
  change 0 < w at hw
  have ht' := mul_pos hg (sq_pos_of_pos hw)
  have hp : ‖v.periodized hw‖ = D := by
    unfold D
    rw [← v.periodized_norm_sq hw hr, Real.sqrt_sq (norm_nonneg _)]
  rw [Pulse.raw,dif_pos hw]
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht' (v.periodized hw)] with x hx
  rw [hx]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hp]
  exact (mul_le_mul_of_nonneg_right (h ht' ht.le x) he).trans_eq
    (by rw [mul_inv_rev,div_eq_mul_inv]; ring)

theorem chosen_size (unit : Bool) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ y, ∀ᵐ x ∂μ, ‖chosen v unit w y x‖ ≤ B/w^2 := by
  obtain ⟨C,hC,h⟩ := raw_size v
  let D := ‖v.euclidean v.γ‖⁻¹
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨2*D*C,by positivity,?_⟩
  filter_upwards [h,v.fixed_limit (by norm_num : (0:ℝ) < 1/2)] with w hw hh
  intro y
  have hs : MeasurePreserving (fun z : UnitTorus => z-y) μ μ := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-y))
  have hb : ∀ᵐ x ∂μ, ‖v.fixed w y x‖ ≤ D*(C/w^2) := by
    filter_upwards [torusTranslationIsometry_coe y ((D:ℂ) • v.raw w),
      hs.quasiMeasurePreserving.ae (Lp.coeFn_smul (D:ℂ) (v.raw w)),
      hs.quasiMeasurePreserving.ae hw] with x hx he hu
    change v.fixed w y x = _ at hx
    rw [hx,he,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left hu hd
  have hm : D*(C/w^2) ≤ 2*D*C/w^2 := by
    rw [show 2*D*C/w^2 = 2*(D*(C/w^2)) by ring]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  cases unit
  · exact hb.mono fun _ hx => hx.trans hm
  change ∀ᵐ x ∂μ, ‖v.probe w y x‖ ≤ _
  rw [unit_eq]
  have hv : 1/2 ≤ ‖v.fixed w y‖ := by linarith only [(abs_lt.mp (hh y)).1]
  have hu : ‖v.fixed w y‖⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num : (0:ℝ)<1/2) hv).trans_eq (by norm_num)
  filter_upwards [hb,Lp.coeFn_smul ‖v.fixed w y‖⁻¹ (v.fixed w y)] with x hx he
  rw [he,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul hu hx (norm_nonneg _) (by norm_num)).trans_eq (by ring)
end PulseLimit


theorem Family.uniform_size {β : ℝ} {q : Plan β} {m : Method q.setup} (k : Family m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ (i : Fin (m.probes w).m) (y : UnitTorus),
        ∀ᵐ x ∂(volume : Measure UnitTorus), ‖(m.probes w).p i y x‖ ≤ B/w^2 := by
  obtain ⟨unit,h⟩ := k.identify
  choose D hd hu using fun i => PulseLimit.chosen_size (Pulse.orbit k.u i) unit
  refine ⟨∑ i, D i,Finset.sum_nonneg fun i _ => hd i,?_⟩
  filter_upwards [eventually_all.mpr hu] with w hw
  intro i y
  obtain ⟨l,hl⟩ := h w i y
  rw [hl]
  refine (hw l y).mono fun x hx => hx.trans ?_
  exact div_le_div_of_nonneg_right
    (Finset.single_le_sum (f:=D) (fun i _ => hd i) (Finset.mem_univ l)) (sq_nonneg _)

end Critical.Shield.Alarm
