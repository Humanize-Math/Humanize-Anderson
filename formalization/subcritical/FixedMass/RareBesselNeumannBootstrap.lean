import FixedMass.RareBesselL4Source
import FixedMass.RareBesselTailOperator
import FixedMass.RarePotentialTail
import FixedMass.RarePositiveNeumannBootstrap
import FixedMass.RareHeatInitialLp

/-! The limiting weak solution lies in the actual L⁴ and form domains.
The Bessel gain needed for the iteration follows from Talenti's inequality. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem rareBessel_memLp_bounded_mul_two {f g : Coordinates 4 → ℝ}
    (hf : MemLp f 2 volume) (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hG : ∀ x, ‖g x‖ ≤ C) : MemLp (fun x => g x*f x) 2 volume := by
  have hDom : MemLp (fun x => C*‖f x‖) 2 volume := hf.norm.const_mul C
  refine hDom.mono' (hg.mul hf.aestronglyMeasurable) (.of_forall fun x => ?_)
  change ‖g x*f x‖ ≤ C*‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hG x) (norm_nonneg _)

private theorem norm_rareEuclidean_toLp_eq_sqrt {f : Coordinates 4 → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x,(f x)^2) := by
  let F : EuclideanRealL2 := hf.toLp f
  have h : ‖F‖^2 = ∫ x,(f x)^2 := by
    rw [← rareL2_integral_sq]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx => congrArg (· ^ (2 : ℕ)) hx)
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

theorem memLp_four_of_rareBessel_weak_bound
    (hSobolev : TalentiSharpSobolev4)
    {p : ℝ≥0∞} (hp₂ : 2 < p) (hp₄ : p < 4)
    {u F₂ h : Coordinates 4 → ℝ} (hu₂ : MemLp u 2 volume) (hup : MemLp u p volume)
    (hu₀ : ∀ x, 0 ≤ u x) (hF₂ : MemLp F₂ 2 volume) (hh : MemLp h 2 volume)
    (hLe : u ≤ᵐ[(volume : Measure (Coordinates 4))]
      (fun x => rareBesselConvolution F₂ x+rareBesselConvolution (fun y => |h y| * u y) x)) :
    MemLp u 4 volume := by
  letI : Fact (1 ≤ p) := ⟨le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp₂.le⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C,hC,hT⟩ := exists_rareBesselTailOperator hSobolev (q := p) hp₂ hp₄.le
  obtain ⟨D,hD,hS⟩ := exists_rareBesselTailOperator hSobolev (q := 4) (by norm_num) le_rfl
  let d : ℝ := max (max C D) 1
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCd : C ≤ d := (le_max_left _ _).trans (le_max_left _ _)
  have hDd : D ≤ d := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨h₀,h₁,M,hM,hSplit,h₀₀,h₁₀,h₀B,h₀₂,h₁₂,hTail⟩ :=
    exists_rarePotential_bounded_small_L2_tail h hh (ε := d⁻¹) (inv_pos.mpr hd)
  obtain ⟨T,hTnorm,hTmono,hTae⟩ := hT h₁ h₁₂ h₁₀
  obtain ⟨S,hSnorm,hSmono,hSae⟩ := hS h₁ h₁₂ h₁₀
  have hSmall : d*‖h₁₂.toLp h₁‖ < 1 := by
    rw [norm_rareEuclidean_toLp_eq_sqrt]
    exact (mul_lt_mul_of_pos_left hTail hd).trans_eq (mul_inv_cancel₀ hd.ne')
  have hTlt : ‖T‖ < 1 := hTnorm.trans_lt ((mul_le_mul_of_nonneg_right hCd (norm_nonneg _)).trans_lt hSmall)
  have hSlt : ‖S‖ < 1 := hSnorm.trans_lt ((mul_le_mul_of_nonneg_right hDd (norm_nonneg _)).trans_lt hSmall)
  have hSame (v : RareRealLp p) (w : RareRealLp 4)
      (hVW : ⇑v =ᵐ[(volume : Measure (Coordinates 4))] ⇑w) :
      ⇑(T v) =ᵐ[(volume : Measure (Coordinates 4))] ⇑(S w) := by
    have hConv : rareBesselConvolution (fun y => h₁ y*v y) =ᵐ[(volume : Measure (Coordinates 4))]
        rareBesselConvolution (fun y => h₁ y*w y) :=
      .of_forall (congrFun (rareBesselLp_convolution_add_same v w hVW h₁))
    exact (hTae v).trans (hConv.trans (hSae w).symm)
  let G₀ (x : Coordinates 4) := h₀ x*u x
  let G₁ (x : Coordinates 4) := h₁ x*u x
  let G₂ (x : Coordinates 4) := |h x| * u x
  have hg₀₂ : MemLp G₀ 2 volume := rareBessel_memLp_bounded_mul_two hu₂ h₀₂.aestronglyMeasurable
    (fun x => by rw [Real.norm_of_nonneg (h₀₀ x)]; exact h₀B x)
  have hg₀ : Integrable G₀ := h₀₂.integrable_mul hu₂
  have hg₁ : Integrable G₁ := h₁₂.integrable_mul hu₂
  let H (x : Coordinates 4) := F₂ x+G₀ x
  let f := rareBesselConvolution H
  have hH : MemLp H 2 volume := hF₂.add hg₀₂
  have hf₂ : MemLp f 2 volume := rareBesselConvolution_memLp_two hH
  have hf₄ : MemLp f 4 volume := rareBesselConvolution_memLp_four_of_two hSobolev hH
  have hfp : MemLp f p volume := memLp_between_two_four_rare hf₂ hf₄ hp₂.le hp₄.le
  let U : RareRealLp p := hup.toLp u
  let Fp : RareRealLp p := hfp.toLp f
  let Fq : RareRealLp 4 := hf₄.toLp f
  have hFpFq : ⇑Fp =ᵐ[(volume : Measure (Coordinates 4))] ⇑Fq :=
    hfp.coeFn_toLp.trans hf₄.coeFn_toLp.symm
  have hU₀ : 0 ≤ U := (Lp.coeFn_nonneg U).1 (hup.coeFn_toLp.mono fun x hx => by
    change 0 ≤ U x
    rw [hx]
    exact hu₀ x)
  have hUae : ⇑(T U) =ᵐ[(volume : Measure (Coordinates 4))] rareBesselConvolution G₁ :=
    (hTae U).trans (.of_forall fun x => congrFun
      (rareBesselConvolution_congr (hup.coeFn_toLp.mono fun y hy => congrArg (h₁ y * ·) hy)) x)
  have hG₂ : rareBesselConvolution G₂ = rareBesselConvolution (fun x => G₀ x+G₁ x) := by
    apply rareBesselConvolution_congr
    exact .of_forall fun x => by
      change |h x| * u x = h₀ x*u x+h₁ x*u x
      rw [hSplit x,add_mul]
  have hUle : U ≤ Fp+T U := by
    apply (Lp.coeFn_le U (Fp+T U)).1
    filter_upwards [hLe,hup.coeFn_toLp,hfp.coeFn_toLp,hUae,Lp.coeFn_add Fp (T U),
      ae_integrable_rareBesselConvolution_row_two hF₂,ae_integrable_rareBesselConvolution_row_one hg₀,
      ae_integrable_rareBesselConvolution_row_one hg₁] with x hx hU hFp hT hSum hI₂ hI₀ hI₁
    change U x ≤ (Fp+T U) x
    rw [hU,hSum,Pi.add_apply,hFp,hT]
    change u x ≤ rareBesselConvolution H x+rareBesselConvolution G₁ x
    rw [show H = (fun x => F₂ x+G₀ x) from rfl,rareBesselConvolution_add_row x hI₂ hI₀,add_assoc]
    change u x ≤ rareBesselConvolution F₂ x+rareBesselConvolution G₂ x at hx
    rw [hG₂,rareBesselConvolution_add_row x hI₀ hI₁] at hx
    exact hx
  exact (memLp_of_positive_Neumann_bootstrap T S hTlt hSlt hTmono hSame Fp Fq hFpFq
    U hU₀ hUle).ae_eq hup.coeFn_toLp

theorem rare_form_energy_of_Lp_weakEquation
    (hSobolev : TalentiSharpSobolev4)
    (u F : EuclideanRealL2) {p : ℝ≥0∞} (hp₂ : 2 < p) (hp₄ : p < 4)
    (hu : MemLp (⇑u) p volume) (h B : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    {μ : ℝ} (hμ : 0 < μ) (hB : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B x)
    (hBu : Integrable (fun x => B x*u x))
    (hEq : hasWeakNegativeLaplacian4 u (fun x => F x+rareFormFirstSource h B μ u x)) :
    ∃ du : Fin 4 → EuclideanRealL2, hasWeakGradient4 u (fun i => du i) ∧
      Integrable (fun x => B x*(u x)^2) ∧
      gradientEnergy4 (fun i => du i)+μ*(∫ x,B x*(u x)^2) ≤
        (∫ x,F x*u x)+(∫ x,h x*(u x)^2) := by
  have hU := rareKatoBessel_order_of_weakEquation u F h B hh hμ.le hB hBu hEq
  have hu₂ : MemLp (fun x => |u x|) 2 volume := by simpa only [Real.norm_eq_abs] using (Lp.memLp u).norm
  have hup : MemLp (fun x => |u x|) p volume := by simpa only [Real.norm_eq_abs] using hu.norm
  have hF : MemLp (fun x => |F x|+|u x|) 2 volume := by
    simpa only [Real.norm_eq_abs,Pi.add_apply] using (Lp.memLp F).norm.add hu₂
  have h₄abs := memLp_four_of_rareBessel_weak_bound hSobolev hp₂ hp₄ hu₂ hup
    (fun x => abs_nonneg (u x)) hF hh hU
  have h₄ : MemLp (⇑u) 4 volume := h₄abs.mono' (Lp.memLp u).aestronglyMeasurable
    (.of_forall fun x => (Real.norm_eq_abs (u x)).le)
  exact rare_form_energy_of_L4_weakEquation u F h B hh h₄ hμ hB hBu hEq

theorem rare_form_energy_of_heat_rate_weakEquation
    (hSobolev : TalentiSharpSobolev4) (u F : EuclideanRealL2)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hRate : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖rareEuclideanHeatAtTime t u-u‖ ≤ C*t^β)
    (h B : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    {μ : ℝ} (hμ : 0 < μ) (hB : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B x)
    (hBu : Integrable (fun x => B x*u x))
    (hEq : hasWeakNegativeLaplacian4 u (fun x => F x+rareFormFirstSource h B μ u x)) :
    ∃ du : Fin 4 → EuclideanRealL2, hasWeakGradient4 u (fun i => du i) ∧
      Integrable (fun x => B x*(u x)^2) ∧
      gradientEnergy4 (fun i => du i)+μ*(∫ x,B x*(u x)^2) ≤
        (∫ x,F x*u x)+(∫ x,h x*(u x)^2) := by
  obtain ⟨p,hp₂,hp₄,hu⟩ := exists_memLp_between_two_four_of_rareHeat_defect u hC hβ hRate
  exact rare_form_energy_of_Lp_weakEquation hSobolev u F hp₂ hp₄ hu h B hh hμ hB hBu hEq

end FixedMass
