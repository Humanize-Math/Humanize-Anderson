import FixedMass.RareAddedPotentialLimit
import FixedMass.RareWeakLimitTesting
import FixedMass.RareEuclideanHeat
import Mathlib.Topology.MetricSpace.Thickening

/-! Marked local energy convergence for a moving parallel set whose
boundary level has zero Lebesgue measure. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

private def rareParallelRamp (A : Set (Coordinates 4)) (r d : ℝ) (x : Coordinates 4) : ℝ :=
  max 0 (min 1 ((r-infDist x A)/d))

private theorem rareParallelRamp_nonneg (A : Set (Coordinates 4)) (r d : ℝ) (x : Coordinates 4) :
    0 ≤ rareParallelRamp A r d x := le_max_left _ _

private theorem rareParallelRamp_le_one (A : Set (Coordinates 4)) (r d : ℝ) (x : Coordinates 4) :
    rareParallelRamp A r d x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private theorem rareParallelRamp_zero {A : Set (Coordinates 4)} {r d : ℝ} (hd : 0 < d)
    {x : Coordinates 4} (hx : r ≤ infDist x A) : rareParallelRamp A r d x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd.le))

private theorem rareParallelRamp_one {A : Set (Coordinates 4)} {r d : ℝ} (hd : 0 < d)
    {x : Coordinates 4} (hx : infDist x A ≤ r-d) : rareParallelRamp A r d x = 1 := by
  have h : 1 ≤ (r-infDist x A)/d := (le_div_iff₀ hd).mpr (by linarith)
  rw [rareParallelRamp,min_eq_left h,max_eq_right zero_le_one]

private theorem rareParallelRamp_lipschitz (A : Set (Coordinates 4)) (r : ℝ) {d : ℝ} (hd : 0 < d) :
    LipschitzWith ⟨d⁻¹,inv_nonneg.mpr hd.le⟩ (rareParallelRamp A r d) := by
  let C : ℝ≥0 := ⟨d⁻¹,inv_nonneg.mpr hd.le⟩
  have hLip : LipschitzWith C (fun x : Coordinates 4 => (r-infDist x A)/d) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    have h := (lipschitzWith_iff_dist_le_mul.mp (lipschitz_infDist_pt (s := A)) x y)
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at h
    rw [Real.dist_eq,← sub_div,show r-infDist x A-(r-infDist y A) =
      -(infDist x A-infDist y A) by ring,abs_div,abs_neg,abs_of_pos hd]
    change |infDist x A-infDist y A|/d ≤ d⁻¹*dist x y
    rw [div_eq_mul_inv,mul_comm (d⁻¹)]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hd.le)
  exact (hLip.const_min _).const_max _

private theorem rareParallelRamp_compact (A : NonemptyCompacts (Coordinates 4)) (r : ℝ)
    {d : ℝ} (hd : 0 < d) : HasCompactSupport (rareParallelRamp (A : Set (Coordinates 4)) r d) := by
  obtain ⟨M,hM⟩ := A.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  have hK : IsCompact (closedBall (0 : Coordinates 4) (M+r)) := isCompact_closedBall _ _
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
  intro x hx
  have hLt : infDist x (A : Set (Coordinates 4)) < r := by
    by_contra hn
    exact hx (rareParallelRamp_zero hd (le_of_not_gt hn))
  obtain ⟨y,hy,hyD⟩ := A.isCompact.isClosed.exists_infDist_eq_dist A.nonempty x
  rw [Metric.mem_closedBall,dist_zero_right]
  have hT := (norm_le_insert' x y).trans
    (add_le_add (show ‖y‖ ≤ M from hM y hy) (show ‖x-y‖ ≤ r by rw [← dist_eq_norm,← hyD]; exact hLt.le))
  exact hT

private theorem integrable_rareParallelRamp_sq (A : Set (Coordinates 4)) (r : ℝ) {d : ℝ} (hd : 0 < d)
    (u : EuclideanRealL2) : Integrable (fun x => rareParallelRamp A r d x*(u x)^2) := by
  have hI := rareEuclideanL2_integrable_sq u
  refine hI.mono' ((rareParallelRamp_lipschitz A r hd).continuous.measurable.aestronglyMeasurable.mul
    hI.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (rareParallelRamp_nonneg A r d x) (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (rareParallelRamp_le_one A r d x)

private theorem eventually_rareParallelRamp_sandwich
    (A : ℕ → NonemptyCompacts (Coordinates 4)) (A₀ : NonemptyCompacts (Coordinates 4))
    (hA : Tendsto (fun n => hausdorffDist (A n : Set (Coordinates 4)) A₀) atTop (𝓝 0))
    (r : ℕ → ℝ) {r₀ : ℝ} (hr : Tendsto r atTop (𝓝 r₀)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ x : Coordinates 4,
      rareParallelRamp A₀ (r₀-d) d x ≤ (rareAddedRegion (A n : Set (Coordinates 4)) (r n)).indicator
        (fun _ => (1 : ℝ)) x ∧
      (rareAddedRegion (A n : Set (Coordinates 4)) (r n)).indicator (fun _ => (1 : ℝ)) x ≤
        rareParallelRamp A₀ (r₀+2*d) d x := by
  filter_upwards [eventually_rareAddedRegion_same_away_from_level A A₀ hA r hr hd] with n hn x
  by_cases hx : x ∈ rareAddedRegion (A n : Set (Coordinates 4)) (r n)
  · rw [indicator_of_mem hx]
    refine ⟨rareParallelRamp_le_one _ _ _ _,?_⟩
    apply le_of_eq
    symm
    refine rareParallelRamp_one hd ?_
    by_contra! hFar
    have hDist : d ≤ |infDist x (A₀ : Set (Coordinates 4))-r₀| :=
      (show d ≤ infDist x (A₀ : Set (Coordinates 4))-r₀ by linarith only [hFar]).trans (le_abs_self _)
    have hX : infDist x (A₀ : Set (Coordinates 4)) ≤ r₀ := ((hn x hDist).mp hx).2
    linarith only [hX,hFar,hd]
  · rw [indicator_of_not_mem hx]
    refine ⟨le_of_eq (rareParallelRamp_zero hd ?_),rareParallelRamp_nonneg _ _ _ _⟩
    by_contra! hNear
    have hDist : d ≤ |infDist x (A₀ : Set (Coordinates 4))-r₀| :=
      (show d ≤ -(infDist x (A₀ : Set (Coordinates 4))-r₀) by linarith only [hNear]).trans (neg_le_abs _)
    exact hx ((hn x hDist).mpr (by
      refine ⟨A₀.nonempty,?_⟩
      linarith only [hNear,hd]))

/-- Local weak convergence of the marked squared mass passes to the
actual moving parallel regions, using their Hausdorff limits and the
absence of mass on the positive distance boundary. -/
theorem tendsto_rareMarkedParallelRegion_sq
    (A : ℕ → NonemptyCompacts (Coordinates 4)) (A₀ : NonemptyCompacts (Coordinates 4))
    (hA : Tendsto (fun n => hausdorffDist (A n : Set (Coordinates 4)) A₀) atTop (𝓝 0))
    (r : ℕ → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr : Tendsto r atTop (𝓝 r₀))
    (V : ℕ × ℕ → EuclideanRealL2) (v : EuclideanRealL2) (μ : ℝ)
    (hMarked : ∀ (χ : Coordinates 4 → ℝ) (C : ℝ≥0), LipschitzWith C χ →
      HasCompactSupport χ → (∀ x, 0 ≤ χ x) → (∀ x, χ x ≤ 1) →
      Tendsto (fun p => ∫ x, χ x*(V p x)^2) rareIteratedLimit (𝓝 (μ*(∫ x, χ x*(v x)^2)))) :
    Tendsto (fun p => ∫ x in rareAddedRegion (A p.2 : Set (Coordinates 4)) (r p.2), (V p x)^2)
      rareIteratedLimit (𝓝 (μ*(∫ x in rareAddedRegion (A₀ : Set (Coordinates 4)) r₀, (v x)^2))) := by
  let d (m : ℕ) : ℝ := ((m : ℝ)+1)⁻¹
  have hd (m : ℕ) : 0 < d m := inv_pos.mpr (by positivity)
  have hd₀ : Tendsto d atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
  let t (up : Bool) (m : ℕ) := if up then r₀+2*d m else r₀-d m
  let χ (up : Bool) (m : ℕ) := rareParallelRamp (A₀ : Set (Coordinates 4)) (t up m) (d m)
  let K := rareAddedRegion (A₀ : Set (Coordinates 4)) r₀
  let a := μ*(∫ x in K,(v x)^2)
  have hNull := rare_measure_infDist_level_zero (A₀ : Set (Coordinates 4)) A₀.isCompact.isClosed hr₀
  have hAE : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), infDist x (A₀ : Set (Coordinates 4)) ≠ r₀ :=
    ae_iff.2 (by simpa only [not_not] using hNull)
  have hConv (up : Bool) : Tendsto (fun m => μ*(∫ x,χ up m x*(v x)^2)) atTop (𝓝 a) := by
    have hPoint : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun m => χ up m x*(v x)^2)
        atTop (𝓝 (K.indicator (fun x => (v x)^2) x)) := by
      filter_upwards [hAE] with x hx
      let D := infDist x (A₀ : Set (Coordinates 4))
      by_cases hDx : D < r₀
      · have hxK : x ∈ K := ⟨A₀.nonempty,hDx.le⟩
        rw [indicator_of_mem hxK]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hd₀.eventually (gt_mem_nhds (half_pos (sub_pos.mpr hDx)))] with m hm
        have hIn : D ≤ t up m-d m := by cases up <;> simp [t] <;> linarith only [hm,hDx,(hd m).le]
        rw [show χ up m x = 1 from rareParallelRamp_one (hd m) hIn,one_mul]
      · have hDx' : r₀ < D := lt_of_le_of_ne (le_of_not_gt hDx) (Ne.symm hx)
        have hxK : x ∉ K := fun h => (not_le_of_gt hDx') h.2
        rw [indicator_of_not_mem hxK]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hd₀.eventually (gt_mem_nhds (half_pos (sub_pos.mpr hDx')))] with m hm
        have hOut : t up m ≤ D := by cases up <;> simp [t] <;> linarith only [hm,hDx',(hd m).le]
        rw [show χ up m x = 0 from rareParallelRamp_zero (hd m) hOut,zero_mul]
    have hI := rareEuclideanL2_integrable_sq v
    have hMeas (m : ℕ) : AEStronglyMeasurable (fun x => χ up m x*(v x)^2) volume :=
      ((rareParallelRamp_lipschitz _ _ (hd m)).continuous.measurable.aestronglyMeasurable.mul hI.aestronglyMeasurable)
    have hDom (m : ℕ) : ∀ᵐ x ∂volume, ‖χ up m x*(v x)^2‖ ≤ (v x)^2 :=
      .of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (rareParallelRamp_nonneg _ _ _ x) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (rareParallelRamp_le_one _ _ _ x)
    have h := (tendsto_integral_of_dominated_convergence _ hMeas hI hDom hPoint).const_mul μ
    have hK : MeasurableSet K := rareAddedRegion_measurable _ _
    rw [integral_indicator hK] at h
    exact h
  rw [Metric.tendsto_nhds]
  intro e he
  have hδ := ((Metric.tendsto_nhds.mp (hConv false)) (e/2) (half_pos he)).and
    ((Metric.tendsto_nhds.mp (hConv true)) (e/2) (half_pos he))
  obtain ⟨m,hmL,hmU⟩ := hδ.exists
  let I (up : Bool) (p : ℕ × ℕ) := ∫ x,χ up m x*(V p x)^2
  have hTest (up : Bool) : Tendsto (I up) rareIteratedLimit (𝓝 (μ*(∫ x,χ up m x*(v x)^2))) :=
    hMarked (χ up m) _ (rareParallelRamp_lipschitz _ _ (hd m)) (rareParallelRamp_compact A₀ _ (hd m))
      (rareParallelRamp_nonneg _ _ _) (rareParallelRamp_le_one _ _ _)
  have hOrder : ∀ᶠ p in rareIteratedLimit, I false p ≤
      (∫ x in rareAddedRegion (A p.2 : Set (Coordinates 4)) (r p.2),(V p x)^2) ∧
      (∫ x in rareAddedRegion (A p.2 : Set (Coordinates 4)) (r p.2),(V p x)^2) ≤ I true p := by
    apply Filter.eventually_curry_iff.2
    refine .of_forall fun j => (eventually_rareParallelRamp_sandwich A A₀ hA r hr (hd m)).mono fun n hn => ?_
    let M := rareAddedRegion (A n : Set (Coordinates 4)) (r n)
    have hV := rareEuclideanL2_integrable_sq (V (j,n))
    have hMi := hV.indicator (rareAddedRegion_measurable (A n : Set (Coordinates 4)) (r n))
    have hL := integrable_rareParallelRamp_sq (A₀ : Set (Coordinates 4)) (r₀-d m) (hd m) (V (j,n))
    have hU := integrable_rareParallelRamp_sq (A₀ : Set (Coordinates 4)) (r₀+2*d m) (hd m) (V (j,n))
    rw [← integral_indicator (rareAddedRegion_measurable (A n : Set (Coordinates 4)) (r n))]
    refine ⟨integral_mono hL hMi (fun x => ?_),integral_mono hMi hU (fun x => ?_)⟩
    all_goals
      change _ ≤ _ 
      have h := hn x
      by_cases hx : x ∈ M
      · simp only [M,indicator_of_mem hx,one_mul] at h ⊢
        first
        | exact mul_le_of_le_one_left (sq_nonneg _) h.1
        | exact le_mul_of_one_le_left (sq_nonneg _) h.2
      · simp only [M,indicator_of_not_mem hx,zero_mul] at h ⊢
        first
        | exact mul_nonpos_of_nonpos_of_nonneg h.1 (sq_nonneg _)
        | exact mul_nonneg h.2 (sq_nonneg _)
  filter_upwards [hOrder,
    (Metric.tendsto_nhds.mp (hTest false)) (e/2) (half_pos he),
    (Metric.tendsto_nhds.mp (hTest true)) (e/2) (half_pos he)] with p hp hpL hpU
  rw [Real.dist_eq,abs_lt] at hmL hmU hpL hpU ⊢
  change -e < (∫ x in rareAddedRegion (A p.2 : Set (Coordinates 4)) (r p.2),(V p x)^2)-a ∧
    (∫ x in rareAddedRegion (A p.2 : Set (Coordinates 4)) (r p.2),(V p x)^2)-a < e
  exact ⟨by linarith only [hp.1,hmL.1,hpL.1],by linarith only [hp.2,hmU.2,hpU.2]⟩

end FixedMass
