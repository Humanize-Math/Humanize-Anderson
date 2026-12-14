import FixedMass.RareGlobalHeat
import FixedMass.RareMorreyHeat

/-! The cutoff heat test used in the weighted error bound is continuous,
compactly supported and has weighted supremum of order (t^{-1}). -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

private theorem rareEuclideanHeatFn_continuous_of_support {t : ℝ} (ht : 0 < t) (u : EuclideanRealL2)
    {E : Set (Coordinates 4)} (hE : IsCompact E)
    (hU : ∀ᵐ y ∂(volume : Measure (Coordinates 4)), y ∉ E → u y = 0) :
    Continuous (rareEuclideanHeatFn t u) := by
  let ν : Measure (Coordinates 4) := volume.restrict E
  letI : IsFiniteMeasure ν := ⟨by
    change (volume.restrict E) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hE.measure_lt_top⟩
  have hEq (x : Coordinates 4) : rareEuclideanHeatFn t u x = ∫ y, euclideanHeat4 t (x-y) * u y ∂ν := by
    rw [rareEuclideanHeatFn,show ν = volume.restrict E from rfl,← integral_indicator hE.measurableSet]
    apply integral_congr_ae
    filter_upwards [hU] with y hy
    by_cases h : y ∈ E
    · rw [indicator_of_mem h]
    · rw [indicator_of_not_mem h]
      simp only [hy h,mul_zero]
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,hEq x]
  let K := ((4*Real.pi*t)^2)⁻¹
  let g (z y : Coordinates 4) := euclideanHeat4 t (z-y) * u y
  have hg (z : Coordinates 4) : AEStronglyMeasurable (g z) ν :=
    (((euclideanHeat4_measurable t).comp (measurable_const.sub measurable_id)).mul
      (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable
  have hBound (z : Coordinates 4) : ∀ᵐ y ∂ν, ‖g z y‖ ≤ K * ‖u y‖ := .of_forall fun y => by
    dsimp only [g,K]
    rw [norm_mul,Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (rareEuclideanHeat_bound ht.le (z-y)) (norm_nonneg _)
  have hInt : Integrable (fun y => K * ‖u y‖) ν :=
    (((Lp.memLp u).restrict (s := E)).norm.integrable (by norm_num)).const_mul K
  have hPoint (y : Coordinates 4) : Tendsto (fun z => g z y) (𝓝 x) (𝓝 (g x y)) := by
    have hCont : Continuous (fun z => g z y) := by
      unfold g euclideanHeat4 squareSum
      fun_prop
    exact hCont.continuousAt
  have h := tendsto_integral_filter_of_dominated_convergence (fun y => K * ‖u y‖)
    (.of_forall hg) (.of_forall hBound) hInt (.of_forall hPoint)
  exact h.congr' (.of_forall fun z => (hEq z).symm)

theorem rareEuclideanHeatFn_continuous {t : ℝ} (ht : 0 < t) (u : EuclideanRealL2) :
    Continuous (rareEuclideanHeatFn t u) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let K := (4*Real.pi*t)⁻¹
  have hK : 0 < K := by dsimp only [K]; positivity
  have hε₃ : 0 < ε/3 := by positivity
  obtain ⟨v,R,hNear,hR⟩ := exists_rareL2_approx_compact u (show 0 < ε/(3*K) by positivity)
  have hDist (y : Coordinates 4) : dist (rareEuclideanHeatFn t v y) (rareEuclideanHeatFn t u y) < ε/3 := by
    rw [dist_eq_norm,← rareEuclideanHeatFn_sub ht]
    refine (rareEuclideanHeat_pointwise_L2 ht (v-u) y).trans_lt ?_
    change K*‖v-u‖ < ε/3
    rw [show ε/3 = K*(ε/(3*K)) by field_simp [hK.ne']; ring]
    exact mul_lt_mul_of_pos_left hNear hK
  have hC := rareEuclideanHeatFn_continuous_of_support ht v (isCompact_closedBall _ _) hR
  filter_upwards [(Metric.tendsto_nhds.mp hC.continuousAt) (ε/3) hε₃] with y hy
  have hTri := dist_triangle (rareEuclideanHeatFn t u y) (rareEuclideanHeatFn t v y)
    (rareEuclideanHeatFn t u x)
  have hTri' := dist_triangle (rareEuclideanHeatFn t v y) (rareEuclideanHeatFn t v x)
    (rareEuclideanHeatFn t u x)
  have hDist' := hDist y
  rw [dist_comm] at hDist'
  linarith only [hDist x,hDist',hTri,hTri',hy]

def rareCutoffHeatProbe (χ : Coordinates 4 → ℝ) (t : ℝ) (u : EuclideanRealL2) (x : Coordinates 4) :=
  χ x * rareEuclideanHeatFn t u x

theorem rareCutoffHeatProbe_continuous {χ : Coordinates 4 → ℝ} (hχ : Continuous χ)
    {t : ℝ} (ht : 0 < t) (u : EuclideanRealL2) :
    Continuous (rareCutoffHeatProbe χ t u) := hχ.mul (rareEuclideanHeatFn_continuous ht u)

theorem rareCutoffHeatProbe_compact {χ : Coordinates 4 → ℝ} (hχ : HasCompactSupport χ)
    (t : ℝ) (u : EuclideanRealL2) :
    HasCompactSupport (rareCutoffHeatProbe χ t u) := hχ.mul_right

def rareProfileWeight (x : Coordinates 4) : ℝ := (1+Real.sqrt (squareSum x)) ^ (12 : ℕ)

theorem rareProfileWeight_nonneg (x : Coordinates 4) : 0 ≤ rareProfileWeight x := by
  unfold rareProfileWeight
  positivity

theorem exists_rareProfileWeight_bounds {χ : Coordinates 4 → ℝ} (hχ : Continuous χ) (hComp : HasCompactSupport χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Coordinates 4, rareProfileWeight x * ‖χ x‖ ≤ B := by
  let f (x : Coordinates 4) := rareProfileWeight x * ‖χ x‖
  have hF : Continuous f := by unfold f rareProfileWeight squareSum; fun_prop
  obtain ⟨B,hB⟩ := hComp.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x ∈ tsupport χ
  · have hNon : 0 ≤ f x := mul_nonneg (rareProfileWeight_nonneg _) (norm_nonneg _)
    exact (le_of_eq (Real.norm_of_nonneg hNon).symm).trans ((hB x hx).trans (le_max_left _ _))
  · have hZero : χ x = 0 :=
      Classical.not_not.mp (fun hn => hx (subset_closure (show x ∈ Function.support χ from hn)))
    rw [hZero,norm_zero,mul_zero]
    exact le_max_right _ _

theorem rareCutoffHeatProbe_weight_bound (χ : Coordinates 4 → ℝ) {B : ℝ}
    (hχ : ∀ x, rareProfileWeight x * ‖χ x‖ ≤ B)
    {t : ℝ} (ht : 0 < t) (u : EuclideanRealL2) (x : Coordinates 4) :
    rareProfileWeight x * ‖rareCutoffHeatProbe χ t u x‖ ≤ B * (4*Real.pi*t)⁻¹ * ‖u‖ := by
  have hB : 0 ≤ B := (mul_nonneg (rareProfileWeight_nonneg x) (norm_nonneg _)).trans (hχ x)
  rw [rareCutoffHeatProbe,norm_mul,← mul_assoc,mul_assoc B]
  exact mul_le_mul (hχ x) (rareEuclideanHeat_pointwise_L2 ht u x) (norm_nonneg _) hB

end FixedMass
