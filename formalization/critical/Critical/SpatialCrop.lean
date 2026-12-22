import Critical.SpatialTranslate
import Critical.RadialCompareUpdate

/-! A distant mask step acts contractively on the supremum of all
weighted norms, regardless of the ratio of the two radii. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Decay Screen.CutHeat Method.MeanPath
variable {κ t n σ : ℝ} {f g : UnitTorusL2}

theorem magnitude (u : UnitTorusL2) :
    ∃ v : UnitTorusL2, ⇑v =ᵐ[ν] fun x => (‖u x‖:ℂ) := by
  let v (x : UnitTorus) := (‖u x‖:ℂ)
  have hc : Measurable v := Complex.continuous_ofReal.measurable.comp
    (Lp.stronglyMeasurable u).measurable.norm
  have he : ∀ x, ‖v x‖ = ‖u x‖ := fun x => by
    rw [show v x = (‖u x‖:ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  have hm : MemLp v 2 ν := (Lp.memLp u).norm.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => (he x).le)
  exact ⟨hm.toLp v,hm.coeFn_toLp⟩

theorem heat_dominates (hσ : 0 < σ) {K : UnitTorus × UnitTorus → ℂ}
    (hm : Measurable K) {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B)
    (hu : ∀ z, ‖K z‖ ≤ Screen.CutHeat.H σ z) (hg : ⇑g =ᵐ[ν] fun x => (‖f x‖:ℂ)) :
    ∀ᵐ x ∂ν, ‖boundedIntegralKernelOperator hm hb hK f x‖ ≤ ‖torusFourierHeat σ hσ.le g x‖ := by
  rw [← torusHeatIntegralOperator_eq_fourier σ hσ]
  filter_upwards [boundedIntegralKernelOperator_coe hm hb hK f,torusHeatIntegralOperator_coe σ hσ g]
    with x hx hx'
  rw [hx,hx',boundedIntegralKernelFn,boundedIntegralKernelFn]
  let a y := Screen.CutHeat.H σ (x,y) * ‖f y‖
  have hi : Integrable a ν := by
    obtain ⟨D,_,hd⟩ := torusHeatKernel_bounded (L := 1) hσ
    have hc : Continuous (fun y : UnitTorus => Screen.CutHeat.H σ (x,y)) :=
      (uvCompactTorusHeat4_continuous hσ).comp (continuous_const.sub continuous_id)
    exact ((Lp.memLp f).integrable (by norm_num)).norm.bdd_mul hc.aestronglyMeasurable
      ⟨D,fun y => by
        rw [Real.norm_of_nonneg (heat_nonneg _ _),← heat_norm]
        exact hd _⟩
  have he : (∫ y, torusHeatKernel 1 σ (x,y) * g y ∂ν) = ((∫ y, a y ∂ν : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hg] with y hy
    unfold a
    rw [hy,Complex.ofReal_mul]
    rfl
  rw [he,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun _ =>
    mul_nonneg (heat_nonneg _ _) (norm_nonneg _)))]
  exact norm_integral_le_of_norm_le hi (.of_forall fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _))

theorem cropped (ht : 0 < t) (hn : 0 < n) (h : ∀ x, W x s κ u ≤ A) (x) :
    W x s κ (Sync.heat ht hn u) ≤ A := by
  obtain ⟨v,hv⟩ := magnitude u
  have hσ := div_pos ht (sq_pos_of_pos hn)
  have hi : ∀ᵐ y ∂ν, ‖v y‖ ≤ ‖u y‖ := by
    filter_upwards [hv] with y hy
    rw [hy,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  rw [Sync.heat,operator]
  exact (W_mono _ _ _ (heat_dominates hσ _ _ _ (fun z =>
    (kernel_norm_le _ (χ_range t) z).trans_eq (heat_norm _ _)) hv)).trans
      (W_heat hσ.le (fun p => (W_mono p s κ hi).trans (h p)) x)

theorem cropped_sym (ht : 0 < t) (hn : 0 < n) : (Sync.heat ht hn).adjoint = Sync.heat ht hn := by
  have he (z : UnitTorus × UnitTorus) :
      Screen.CutHeat.kernel (t/n^2) (Seed.χ t) z = conj (Screen.CutHeat.kernel (t/n^2) (Seed.χ t) z.swap) := by
    simp only [Screen.CutHeat.kernel,torusHeatKernel,map_mul,Complex.conj_ofReal,Prod.fst_swap,Prod.snd_swap]
    rw [show Seed.χ t z.swap = Seed.χ t z from χ_symmetric t z.2 z.1,← neg_sub z.1 z.2,compactTorusHeat4_even]
  ext f : 1
  refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,Sync.heat,operator,
    boundedIntegralKernelOperator_inner,boundedIntegralKernelOperator_inner,← integral_conj,
    ← integral_prod_swap]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  simp only [map_mul,starRingEnd_self_apply,Prod.fst_swap,Prod.snd_swap]
  rw [he z]
  ring

theorem W_mask (m : C(UnitTorus,ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1)
    (u : UnitTorusL2) (x : UnitTorus) (s κ : ℝ) :
    W x s κ (Screen.multiplication m u) ≤ W x s κ u := by
  let g : C(UnitTorus,ℂ) := ⟨fun x => (m x:ℂ),Complex.continuous_ofReal.comp m.continuous⟩
  apply W_mono
  filter_upwards [torusMultiplication_coe g u] with y hy
  rw [Screen.multiplication,hy,norm_mul]
  have hg : ‖g y‖ ≤ 1 := by
    change ‖(m y:ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_of_nonneg (hm y).1]
    exact (hm y).2
  exact mul_le_of_le_one_left (norm_nonneg _) hg

theorem W_far (ht : 0 < t) (hn : 0 < n) (hM : 0 ≤ M) (m : C(UnitTorus,ℝ))
    (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ x, W x s κ u ≤ A) (x : UnitTorus) :
    W x s κ (Screen.correction M t (Sync.heat ht hn) (Screen.multiplication m) u) ≤
      M/t*A := by
  rw [Screen.correction,cropped_sym,ContinuousLinearMap.smul_apply,W,map_smul,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (div_nonneg hM ht.le)]
  exact mul_le_mul_of_nonneg_left (cropped ht hn (fun p =>
    (W_mask m hm _ _ _ _).trans (cropped ht hn h p)) x) (by positivity)

end Critical.Shield.Spatial
