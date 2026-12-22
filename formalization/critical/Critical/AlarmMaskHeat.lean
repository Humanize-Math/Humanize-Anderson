import Critical.AlarmMaskChart

/-! The truncated heat obeys the same exponential Schur estimate
as the original heat, so the first commutator is small on the
scale of any fixed rescaled test. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Filter Metric
open scoped ENNReal NNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000


open Screen.CutHeat
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

namespace HalfMask

theorem heat_comm {σ r : ℝ} (hσ : 0 < σ) {χ : UnitTorus × UnitTorus → ℝ}
    (hm : Continuous χ) (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1) (hr : 0 < r)
    (h : C(UnitTorus,ℝ)) (hl : ∀ x y, |h x - h y| ≤ r * dist x y)
    (u : UnitTorusL2) :
    let Φ := operator hσ hm.measurable hc
    ‖Φ (Screen.multiplication h u) - Screen.multiplication h (Φ u)‖ ≤
      (r*Real.sqrt σ*(4*Real.exp 2))*‖u‖ := by
  intro Φ
  have hp := Real.sqrt_pos.mpr hσ
  let a : C(UnitTorus,ℂ) := ⟨fun x => (h x:ℂ),Complex.continuous_ofReal.comp h.continuous⟩
  have hk : LipschitzWith ⟨r,hr.le⟩ a := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    intro x y
    change dist (h x:ℂ) (h y:ℂ) ≤ r * dist x y
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hl x y
  have hK : Continuous (torusHeatKernel 1 σ) :=
    (physicalHeatKernelContinuous (L := 1) σ hσ).continuous
  have hf : Continuous (Screen.CutHeat.kernel σ χ) := (Complex.continuous_ofReal.comp hm).mul hK
  obtain ⟨h₁,h₂⟩ := torusHeatKernel_exponential_schur (β:=1) zero_lt_one hp
  simp only [one_pow,one_mul,mul_one,Real.sq_sqrt hσ.le] at h₁ h₂
  have hh (x y : UnitTorus) :
      ‖Screen.CutHeat.kernel σ χ (x,y)‖*Real.exp (1*(dist x y/Real.sqrt σ)) ≤
        ‖torusHeatKernel 1 σ (x,y)‖*Real.exp (dist x y/Real.sqrt σ) := by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (kernel_norm_le σ hc _) (Real.exp_pos _).le
  have hx (x : UnitTorus) : (∫ y : UnitTorus,
      ‖Screen.CutHeat.kernel σ χ (x,y)‖*Real.exp (1*(dist x y/Real.sqrt σ))) ≤ 4*Real.exp 2 := by
    have H : Continuous (fun y : UnitTorus =>
        ‖torusHeatKernel 1 σ (x,y)‖*Real.exp (dist x y/Real.sqrt σ)) := by fun_prop
    exact (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      (H.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (.of_forall (hh x))).trans (h₁ x)
  have hy (y : UnitTorus) : (∫ x : UnitTorus,
      ‖Screen.CutHeat.kernel σ χ (x,y)‖*Real.exp (1*(dist x y/Real.sqrt σ))) ≤ 4*Real.exp 2 := by
    have H : Continuous (fun x : UnitTorus =>
        ‖torusHeatKernel 1 σ (x,y)‖*Real.exp (dist x y/Real.sqrt σ)) := by fun_prop
    exact (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      (H.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (.of_forall fun x => hh x y)).trans (h₂ y)
  let B := torusHeatKernel_bounded (L:=1) hσ
  have hb : ‖Screen.multiplication h * Φ - Φ * Screen.multiplication h‖ ≤
      r*Real.sqrt σ/1*(4*Real.exp 2) :=
    norm_torusKernel_cutoff_commutator_le hf B.choose_spec.1
      (fun z => (kernel_norm_le σ hc z).trans (B.choose_spec.2 z)) hp zero_lt_one
      (by positivity : 0 ≤ 4*Real.exp 2) hx hy a (fun x => Complex.conj_ofReal _) _ hk
  rw [div_one] at hb
  rw [norm_sub_rev]
  exact ((Screen.multiplication h * Φ - Φ * Screen.multiplication h).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end HalfMask
end Critical.Shield.Alarm
