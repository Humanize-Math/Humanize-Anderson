import Critical.AnnulusFreeGradientAverage
import Critical.RadialCompareUpdate


noncomputable section
namespace Critical.Shield.Spatial.Fourth
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
open Method.Vary.Gauge.Room
local instance annFreeGradKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "V" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {u v : V} {x y : UnitTorus} {κ r B : ℝ}

set_option maxHeartbeats 560000

open Screen.CutHeat
open Method.MeanPath
open Seed (χ χ_measurable χ_range χ_outer)

private theorem average_total {σ : ℝ} (hσ : 0 < σ) {g : UnitTorus → ℝ}
    (hi : Integrable g ν) :
    let F (a b : UnitTorus) := H σ (a,b) * g b
    Integrable (fun a => ∫ b, F a b ∂ν) ν ∧
      (∫ a, ∫ b, F a b ∂ν ∂ν) = ∫ b, g b ∂ν := by
  intro F
  have hh : Continuous (H σ) :=
    (uvCompactTorusHeat4_continuous hσ).comp (continuous_fst.sub continuous_snd)
  have he := (torusHeatKernel_bounded (L:=1) hσ).choose_spec
  have hp : Integrable (fun z : UnitTorus × UnitTorus => g z.2) ((ν).prod ν) := by
    simpa only [one_mul] using (integrable_const (μ:=ν) (1:ℝ)).mul_prod hi
  have hf : Integrable (Function.uncurry F) ((ν).prod ν) := by
    refine hp.bdd_mul hh.aestronglyMeasurable ⟨(torusHeatKernel_bounded (L:=1) hσ).choose,fun z => ?_⟩
    rw [Real.norm_of_nonneg (heat_nonneg _ _),← heat_norm]
    exact he.2 z
  refine ⟨hf.integral_prod_left,?_⟩
  rw [integral_integral_swap hf]
  simp_rw [F,integral_mul_const,column_mass hσ,one_mul]

private theorem weighted_heat_row {n t : ℝ} (ht : 0 < t) (hn : 0 < n)
    (hk : 0 ≤ κ) (hr : 0 < r) (hs : Real.sqrt t ≤ 2*r) (x : UnitTorus) (u : V)
    (hi : Integrable (fun y => (Real.exp (3*κ)*‖weightedColumn κ r x u y‖)^8) ν) :
    ∀ᵐ a ∂ν, ‖weightedColumn κ r x (Sync.heat ht hn u) a‖^8 ≤
      ∫ b, H (t/n^2) (a,b) * (Real.exp (3*κ)*‖weightedColumn κ r x u b‖)^8 ∂ν := by
  let σ := t/n^2
  have hσ : 0 < σ := div_pos ht (sq_pos_of_pos hn)
  have hB := (torusHeatKernel_bounded (L:=1) hσ).choose_spec
  have hm := Screen.CutHeat.kernel_measurable σ (χ_measurable t)
  have hK := fun z => (kernel_norm_le σ (χ_range t) z).trans (hB.2 z)
  have he := boundedIntegralKernelOperator_coe hm hB.1 hK u
  filter_upwards [torusMultiplication_coe (radial κ r x) (Sync.heat ht hn u),he] with a ha hu
  rw [weightedColumn,ha]
  unfold Sync.heat Screen.CutHeat.operator
  rw [hu,boundedIntegralKernelFn,← integral_const_mul]
  have hh : Continuous (H σ) :=
    (uvCompactTorusHeat4_continuous hσ).comp (continuous_fst.sub continuous_snd)
  have hq : Continuous (fun b => H σ (a,b)) := hh.comp (continuous_const.prodMk continuous_id)
  have hgi := hi.bdd_mul hq.aestronglyMeasurable
    ⟨(torusHeatKernel_bounded (L:=1) hσ).choose,fun b => (Real.norm_of_nonneg (heat_nonneg σ (a,b))).le.trans
      ((heat_norm σ (a,b)).ge.trans (hB.2 _))⟩
  refine gradient_average (μ:=fun b => H σ (a,b)) (fun b => heat_nonneg _ _)
    (row_mass hσ a) ((boundedIntegralKernel_slice hm hK u a).const_mul _) hgi ?_
  filter_upwards [torusMultiplication_coe (radial κ r x) u] with b hb
  refine ⟨mul_nonneg (Real.exp_pos _).le (norm_nonneg _),?_⟩
  by_cases hab : Real.sqrt t/10 ≤ dist a b
  · rw [Screen.CutHeat.kernel,χ_outer ht _ _ hab,Complex.ofReal_zero,zero_mul,zero_mul,mul_zero,norm_zero]
    exact mul_nonneg (heat_nonneg _ _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  rw [weightedColumn,hb]
  simp only [norm_mul,radial,ContinuousMap.coe_mk,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hab' : Real.exp (3*κ*(dist a x/r)) ≤
      Real.exp (3*κ) * Real.exp (3*κ*(dist b x/r)) := by
    rw [←Real.exp_add,Real.exp_le_exp]
    have hax : dist a x/r ≤ 1 + dist b x/r := by
      have hab₀ : dist a b ≤ r := by linarith only [not_le.mp hab,hs,hr]
      simpa only [add_div,div_self hr.ne'] using div_le_div_of_nonneg_right
        ((dist_triangle a b x).trans (add_le_add hab₀ (le_refl (dist b x)))) hr.le
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hax
      (show 0 ≤ 3*κ by positivity)
  have hk' : ‖Screen.CutHeat.kernel σ (χ t) (a,b)‖ ≤ H σ (a,b) :=
    (kernel_norm_le σ (χ_range t) _).trans_eq (heat_norm _ _)
  refine (mul_le_mul hab' (mul_le_mul_of_nonneg_right hk' (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq ?_
  ring

theorem weighted_heat_eighth {n t T : ℝ} (ht : 0 < t) (hn : 0 < n)
    (hk : 0 ≤ κ) (hr : 0 < r) (hs : Real.sqrt t ≤ 2*r) (x : UnitTorus) (u : V)
    (hi : Integrable (fun y => ‖weightedColumn κ r x u y‖^8) ν)
    (hb : (∫ y, ‖weightedColumn κ r x u y‖^8 ∂ν) ≤ T) :
    let f := fun y => ‖weightedColumn κ r x (Sync.heat ht hn u) y‖^8
    Integrable f ν ∧ (∫ y, f y ∂ν) ≤ Real.exp (3*κ)^8*T := by
  intro f
  have he : Integrable (fun y => (Real.exp (3*κ)*‖weightedColumn κ r x u y‖)^8) ν := by
    simpa only [mul_pow] using hi.const_mul (Real.exp (3*κ)^8)
  have hσ := div_pos ht (sq_pos_of_pos hn)
  have hv := weighted_heat_row ht hn hk hr hs x u he
  obtain ⟨hl,hu⟩ := average_total hσ he
  have hf : Integrable f ν := by
    refine hl.mono' ?_ ?_
    · exact (Lp.aestronglyMeasurable _).norm.pow _
    · filter_upwards [hv] with a ha
      rw [Real.norm_of_nonneg (by unfold f; positivity : 0 ≤ f a)]
      exact ha
  refine ⟨hf,((integral_mono_ae hf hl hv).trans_eq hu).trans ?_⟩
  simp_rw [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end Critical.Shield.Spatial.Fourth
