import Critical.AverageProjection

/-! Only the discarded rows and columns require operator estimates.
The retained block is integrated by polarization on a single fixed
space, chosen before varying the real displacement. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable (S : Submodule ℂ UnitTorusL2) [FiniteDimensional ℂ S]
  {A : ℝ → UnitTorusOperator} {B H h : ℝ}

theorem absorb (T : UnitTorusOperator)
    (hl : ‖(1-proj S)*T‖ ≤ H + ‖T‖/4) (hr : ‖T*(1-proj S)‖ ≤ H + ‖T‖/4) :
    ‖T‖ ≤ 4*H + 2*‖proj S*T*proj S‖ := by
  let L := proj S
  have he : T = (1-L)*T + L*(T*(1-L)) + L*T*L := by noncomm_ring
  have hb : ‖T‖ ≤ ‖(1-L)*T‖ + ‖L*(T*(1-L))‖ + ‖L*T*L‖ :=
    (congrArg norm he).le.trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  have hc : ‖L*(T*(1-L))‖ ≤ H + ‖T‖/4 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (proj_norm S)).trans hr)
  change ‖T‖ ≤ 4*H + 2*‖L*T*L‖
  change ‖(1-L)*T‖ ≤ _ at hl
  linarith only [hb,hc,hl]

theorem Average.total (hA : Average A B) (hc : Continuous A) (hh : 0 < h) (hu : h ≤ 1)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) h, ‖(1-proj S)*A t‖ ≤ H + ‖A t‖/4)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) h, ‖A t*(1-proj S)‖ ≤ H + ‖A t‖/4) :
    h⁻¹*(∫ t in Set.Icc (0:ℝ) h, ‖A t‖) ≤ 4*H +
      h⁻¹*(2*((Module.finrank ℂ S:ℝ)^2 * (4*B))) := by
  let F (t) := ‖proj S * A t * proj S‖
  have hf : Continuous F := ((continuous_const.mul hc).mul continuous_const).norm
  have hg : IntegrableOn F (Set.Icc (0:ℝ) h) := hf.continuousOn.integrableOn_Icc
  have h₁ : (∫ t in Set.Icc (0:ℝ) h, F t) ≤ (Module.finrank ℂ S:ℝ)^2 * (4*B) :=
    (setIntegral_mono_set hf.continuousOn.integrableOn_Icc (.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun _ hx =>
        Set.Icc_subset_Icc (by norm_num : (-1:ℝ) ≤ 0) hu hx)).trans (hA.compressed S hc)
  have hi : IntegrableOn (fun t => 4*H+2*F t) (Set.Icc (0:ℝ) h) :=
    (continuous_const.add (continuous_const.mul hf)).continuousOn.integrableOn_Icc
  have he := setIntegral_mono_on hc.norm.continuousOn.integrableOn_Icc hi
    measurableSet_Icc (fun t ht => absorb S (A t) (hl t ht) (hr t ht))
  refine (mul_le_mul_of_nonneg_left he (inv_pos.mpr hh).le).trans ?_
  rw [integral_add (integrable_const _) (hg.const_mul 2),setIntegral_const,
    Real.volume_real_Icc_of_le hh.le,sub_zero,smul_eq_mul,integral_const_mul,
    mul_add,inv_mul_cancel_left₀ hh.ne']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (by positivity))

end Critical.LocalAverage
