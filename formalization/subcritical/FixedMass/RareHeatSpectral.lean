import FixedMass.RareGlobalHeat
import FixedMass.RareRescaling

/-! Real spatial forms of the massive and compensated Fourier heat multipliers. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {L : ℝ} [Fact (0 < L)]

def rareRealOperator :
    (PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) →ₗ[ℝ] (TorusRealL2 L →L[ℝ] TorusRealL2 L) where
  toFun A :=
    let μ : Measure (PAMTorus L) := volume
    Complex.reCLM.compLpL 2 μ ∘L A.restrictScalars ℝ ∘L Complex.ofRealCLM.compLpL 2 μ
  map_add' A B := by ext f : 1; simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_restrictScalars',map_add]
  map_smul' c A := by ext f : 1; simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_restrictScalars',map_smul,RingHom.id_apply]

theorem rareRealOperator_norm_le (A : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) :
    ‖rareRealOperator A‖ ≤ ‖A‖ := by
  let μ : Measure (PAMTorus L) := volume
  let R := Complex.reCLM.compLpL 2 μ
  let J := Complex.ofRealCLM.compLpL 2 μ
  let H := A.restrictScalars ℝ
  have hr : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one fun z => by
      simpa only [one_mul,Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have hj : ‖Complex.ofRealCLM‖ ≤ 1 :=
    Complex.ofRealCLM.opNorm_le_bound zero_le_one fun z => by
      simp only [one_mul, Complex.ofRealCLM_apply, Complex.norm_real, le_refl]
  have hR : ‖R‖ ≤ 1 := (Complex.reCLM.norm_compLpL_le (p := 2) (μ := μ)).trans hr
  have hJ : ‖J‖ ≤ 1 := (Complex.ofRealCLM.norm_compLpL_le (p := 2) (μ := μ)).trans hj
  have hH : ‖H‖ = ‖A‖ := ContinuousLinearMap.norm_restrictScalars _
  change ‖R ∘L H ∘L J‖ ≤ ‖A‖
  calc
    _ ≤ ‖R‖ * ‖H ∘L J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖H‖ * 1) := mul_le_mul hR
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hJ (norm_nonneg _)))
      (norm_nonneg _) zero_le_one
    _ = _ := by rw [one_mul,mul_one,hH]

theorem rareRealOperator_one : rareRealOperator (L := L) 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  let μ : Measure (PAMTorus L) := volume
  let J := Complex.ofRealCLM.compLpL 2 μ
  let R := Complex.reCLM.compLpL 2 μ
  change ⇑(R (J u)) =ᵐ[μ] ⇑u
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL u,Complex.reCLM.coeFn_compLpL (J u)] with x h₁ h₂
  change (R (J u)) x = u x
  rw [h₂]
  change (J u x).re = u x
  rw [h₁]
  rfl

theorem rareRealOperator_torusFourierHeat (t : ℝ) (ht : 0 ≤ t) :
    rareRealOperator (torusFourierHeat (L := L) t ht) = rareTorusRealHeat t ht := rfl

def rareTorusMassiveHeat (m t : ℝ) (ht : 0 ≤ t) : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  (Real.exp (-(t*m)) : ℂ) • torusFourierHeat t ht

theorem rareTorusMassiveHeat_repr (m t : ℝ) (ht : 0 ≤ t) (f : PhysicalTorusL2 L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (rareTorusMassiveHeat (L := L) m t ht f) k =
      (freeHeatSymbol t (rareMassiveTorusFrequency L m k) : ℂ) * (torusOperatorFourierBasis L).repr f k := by
  simp only [rareTorusMassiveHeat,ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,torusFourierHeat_repr,torusHeatSymbol,← Complex.ofReal_neg,← Complex.ofReal_exp,
    ← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,freeHeatSymbol,rareMassiveTorusFrequency]
  congr 3
  ring

def rareTorusCompensatedHeat (α m t : ℝ) (hα : α < 1) (ht : 0 < t) :
    PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  (Real.exp (-(t*m)) : ℂ) • torusFourierHeat ((1-α)*t) (mul_nonneg (sub_nonneg.mpr hα.le) ht.le)

/-- The unit-torus compensation in the exact tested equation is transported
by physical dilation to the massive factor times the shorter heat operator. -/
theorem rareTorusCompensatedHeat_rescale (L : ℝ) [Fact (0 < L)] {α m t : ℝ}
    (hα : α < 1) (ht : 0 < t) :
    rareTransportOperator L (rareCompensatedHeat α m t hα ht) =
      rareTorusCompensatedHeat (L := L) α (m / L^2) (L^2 * t) hα
        (mul_pos (sq_pos_of_pos (Fact.out : 0 < L)) ht) := by
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨g,rfl⟩ := (rareTorusRescaling L).surjective f
  rw [rareTransportOperator_apply]
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  simp only [rareTorusCompensatedHeat,ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,torusFourierHeat_repr,torusHeatSymbol,← Complex.ofReal_neg,← Complex.ofReal_exp,
    ← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,rareTorusRescaling_repr,rareCompensatedHeat,
    massiveHeat_repr,freeHeatSymbol,massiveFrequency,squareSum_periodicFrequency_scale L]
  have hL : 0 < L := Fact.out
  congr 3
  field_simp [hL.ne']
  ring

theorem centeredTorusOperator_real_smul (c : ℝ) (A : TorusRealL2 L →L[ℝ] TorusRealL2 L) (f : EuclideanRealL2) :
    centeredTorusOperator (c • A) f = c • centeredTorusOperator A f := by
  simp only [centeredTorusOperator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,map_smul]

theorem tendsto_rareCenteredCompensatedHeat_strong
    (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ n, 0 < s n) {t α : ℝ}
    (ht : 0 < t) (hα : α < 1)
    (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (f : EuclideanRealL2) :
    Tendsto (fun n => @centeredTorusOperator (L n) (hL₀ n)
      (@rareRealOperator (L n) (hL₀ n) (@rareTorusCompensatedHeat (L n) (hL₀ n) α (m n) (s n) hα (hs₀ n))) f)
      atTop (𝓝 (rareEuclideanHeat (mul_pos (sub_pos.mpr hα) ht) f)) := by
  let q (n : ℕ) := (1-α)*s n
  have hq : Tendsto q atTop (𝓝 ((1-α)*t)) := hs.const_mul (1-α)
  have hq₀ (n : ℕ) : 0 < q n := mul_pos (sub_pos.mpr hα) (hs₀ n)
  have h := tendsto_rareCenteredHeat_strong L q hL₀ hq₀ (mul_pos (sub_pos.mpr hα) ht) hL hq f
  have hc : Tendsto (fun n => Real.exp (-(s n*m n))) atTop (𝓝 1) := by
    simpa only [mul_zero,neg_zero,Real.exp_zero,Function.comp_def] using
      (Real.continuous_exp.tendsto (-(t*0))).comp (hs.mul hm).neg
  have H := hc.smul h
  simp only [one_smul] at H
  refine H.congr' (.of_forall fun n => ?_)
  letI : Fact (0 < L n) := hL₀ n
  change _ = centeredTorusOperator (rareRealOperator (rareTorusCompensatedHeat α (m n) (s n) hα (hs₀ n))) f
  rw [rareTorusCompensatedHeat,show (Real.exp (-(s n*m n)) : ℂ) • torusFourierHeat (L := L n) (q n) (hq₀ n).le =
    (Real.exp (-(s n*m n)) : ℝ) • torusFourierHeat (L := L n) (q n) (hq₀ n).le from rfl,
    map_smul,centeredTorusOperator_real_smul,rareRealOperator_torusFourierHeat]

end FixedMass
