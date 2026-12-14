import FixedMass.RareCenteredChart
import FixedMass.RareOperatorCompactness
import Mathlib.Order.Filter.Curry

/-! Limit testing and the summation of later additions in v9, §7. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

abbrev rareIteratedLimit : Filter (ℕ × ℕ) :=
  (atTop : Filter ℕ).curry (atTop : Filter ℕ)

instance : NeBot rareIteratedLimit := by
  constructor
  intro h
  have hFalse : ∀ᶠ _ in rareIteratedLimit, False := by simp [h]
  obtain ⟨_,hInner⟩ := (Filter.eventually_curry_iff.1 hFalse).exists
  obtain ⟨_,hEmpty⟩ := hInner.exists
  exact hEmpty

theorem rareIteratedLimit_tendsto_iff {X : Type*} [MetricSpace X]
    {a : ℕ × ℕ → X} {b : X} :
    Tendsto a rareIteratedLimit (𝓝 b) ↔
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop, dist (a (j,n)) b < ε := by
  rw [Metric.tendsto_nhds]
  simp only [rareIteratedLimit,Filter.eventually_curry_iff]

theorem tendsto_rareIteratedLimit_of_fixed_limits {X : Type*} [MetricSpace X]
    {a : ℕ × ℕ → X} {b : ℕ → X} {c : X}
    (hInner : ∀ j, Tendsto (fun n ↦ a (j,n)) atTop (𝓝 (b j)))
    (hOuter : Tendsto b atTop (𝓝 c)) : Tendsto a rareIteratedLimit (𝓝 c) := by
  refine rareIteratedLimit_tendsto_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp hOuter (ε/2) (half_pos hε)] with j hj
  filter_upwards [Metric.tendsto_nhds.mp (hInner j) (ε/2) (half_pos hε)] with n hn
  exact (dist_triangle _ (b j) _).trans_lt (by linarith only [hn,hj])

theorem tendsto_inner_of_strong_left_weak_right
    {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {l : Filter I} {v u : I → H} {v₀ u₀ : H} {B : ℝ} (_hB : 0 ≤ B)
    (hBound : ∀ᶠ i in l, ‖u i‖ ≤ B)
    (hStrong : Tendsto v l (𝓝 v₀))
    (hWeak : ∀ f : H, Tendsto (fun i => ⟪f,u i⟫_𝕜) l (𝓝 ⟪f,u₀⟫_𝕜)) :
    Tendsto (fun i => ⟪v i,u i⟫_𝕜) l (𝓝 ⟪v₀,u₀⟫_𝕜) := by
  have hNorm : Tendsto (fun i => ‖v i - v₀‖ * B) l (𝓝 0) := by
    have hv₀ : Tendsto (fun _ : I => v₀) l (𝓝 v₀) := tendsto_const_nhds
    have hC : Tendsto (fun _ : I => B) l (𝓝 B) := tendsto_const_nhds
    simpa only [sub_self,norm_zero,zero_mul] using
      ((hStrong.sub hv₀).norm.mul hC)
  have hZero : Tendsto (fun i => ⟪v i - v₀,u i⟫_𝕜) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hBound.mono fun i hi => ?_) hNorm
    exact (norm_inner_le_norm (𝕜 := 𝕜) _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  convert hZero.add (hWeak v₀) using 1
  · funext i
    rw [inner_sub_left,sub_add_cancel]
  · rw [zero_add]

/-- Weak convergence of the marked form and a vanishing commutator
identify the local marked product for fixed Euclidean inputs. -/
theorem tendsto_marked_local_product_of_commutator
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : Filter I} (W J : I → H →L[ℝ] H) (χ : H →L[ℝ] H) (μ C : ℝ)
    (_hC : 0 ≤ C) (hW : ∀ᶠ i in l, ‖W i‖ ≤ C)
    (hJ : ∀ i f g, ⟪W i f,W i g⟫_ℝ = ⟪f,J i g⟫_ℝ)
    (hWeak : ∀ f g, Tendsto (fun i => ⟪f,J i g⟫_ℝ) l (𝓝 (μ * ⟪f,g⟫_ℝ)))
    (hComm : ∀ g, Tendsto (fun i => χ (W i g) - W i (χ g)) l (𝓝 0))
    (f g : H) :
    Tendsto (fun i => ⟪W i f,χ (W i g)⟫_ℝ) l (𝓝 (μ * ⟪f,χ g⟫_ℝ)) := by
  have hNorm : Tendsto (fun i => (C * ‖f‖) * ‖χ (W i g) - W i (χ g)‖) l (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using tendsto_const_nhds.mul (hComm g).norm
  have hError : Tendsto (fun i => ⟪W i f,χ (W i g) - W i (χ g)⟫_ℝ) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hW.mono fun i hi => ?_) hNorm
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_right
      (((W i).le_opNorm f).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) (norm_nonneg _))
  have hMarked := hWeak f (χ g)
  simp_rw [← hJ] at hMarked
  convert hError.add hMarked using 1
  · funext i
    rw [inner_sub_right,sub_add_cancel]
  · rw [zero_add]

/-- Pass the physical sum over earlier additions through the iterated
limit using an arbitrarily small bound on its tail. -/
theorem tendsto_rare_added_sum
    (a : ℕ → ℕ × ℕ → ℝ) (b tail : ℕ → ℝ) (hb : Summable b)
    (hPoint : ∀ i, Tendsto (a i) rareIteratedLimit (𝓝 (b i)))
    (hTail₀ : Tendsto tail atTop (𝓝 0))
    (hTail : ∀ j₀ ε, 0 < ε → ∀ᶠ p in rareIteratedLimit,
      ‖∑ i ∈ Finset.Ico j₀ p.1, a i p‖ ≤ tail j₀ + ε) :
    Tendsto (fun p : ℕ × ℕ => ∑ i ∈ Finset.range p.1, a i p) rareIteratedLimit (𝓝 (∑'i, b i)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε / 4
  have he : 0 < e := by dsimp only [e]; positivity
  have hT := (Metric.tendsto_nhds.mp hTail₀) e he
  have hB := (Metric.tendsto_nhds.mp hb.hasSum.tendsto_sum_nat) e he
  obtain ⟨j₀,hT₀,hB₀⟩ := (hT.and hB).exists
  have hj : ∀ᶠ p : ℕ × ℕ in rareIteratedLimit, j₀ ≤ p.1 :=
    (eventually_ge_atTop j₀).mono fun _ hj => Eventually.of_forall fun _ => hj
  have hFinite : Tendsto (fun p => ∑ i ∈ Finset.range j₀, a i p) rareIteratedLimit
      (𝓝 (∑ i ∈ Finset.range j₀, b i)) :=
    tendsto_finset_sum _ (fun i _ => hPoint i)
  filter_upwards [hj,(Metric.tendsto_nhds.mp hFinite) e he,hTail j₀ e he] with p hp hFp hTailp
  rw [dist_eq_norm,← Finset.sum_range_add_sum_Ico _ hp]
  rw [dist_eq_norm,sub_zero] at hT₀
  rw [dist_eq_norm] at hFp hB₀
  let A := ∑ i ∈ Finset.range j₀, a i p
  let B := ∑ i ∈ Finset.range j₀, b i
  let T := ∑ i ∈ Finset.Ico j₀ p.1, a i p
  let S := ∑'i, b i
  change ‖A + T - S‖ < ε
  have h₁ : ‖A + T - S‖ ≤ ‖A - B‖ + ‖T‖ + ‖B - S‖ := by
    rw [show A + T - S = (A - B + T) + (B - S) by ring]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have h₂ : tail j₀ < e := (le_abs_self _).trans_lt (by rwa [Real.norm_eq_abs] at hT₀)
  dsimp only [e] at h₂ hFp hTailp hB₀
  linarith only [h₁,h₂,hFp,hTailp,hB₀]

/-- A compactly supported smooth real test and its negative Laplacian
on four-dimensional Euclidean space. -/
structure RareWeakPDETest where
  value : Coordinates 4 → ℝ
  smooth : ContDiff ℝ ∞ value
  compact : HasCompactSupport value

namespace RareWeakPDETest

def negativeLaplacian (k : RareWeakPDETest) (x : Coordinates 4) : ℝ :=
  -(∑ j : Fin 4, iteratedFDeriv ℝ 2 k.value x (fun _ => Pi.single j (1 : ℝ)))

theorem continuous_negativeLaplacian (k : RareWeakPDETest) : Continuous k.negativeLaplacian :=
  (continuous_finset_sum _ fun j _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Coordinates 4) ℝ
      (fun _ => Pi.single j (1 : ℝ))).continuous.comp
      (k.smooth.continuous_iteratedFDeriv (m := 2) (WithTop.coe_le_coe.mpr le_top))).neg

theorem hasCompactSupport_negativeLaplacian (k : RareWeakPDETest) :
    HasCompactSupport k.negativeLaplacian := by
  refine (k.compact.iteratedFDeriv (𝕜 := ℝ) 2).mono' fun x hx => subset_tsupport _ ?_
  intro h
  apply hx
  simp only [negativeLaplacian,h,ContinuousMultilinearMap.zero_apply,Finset.sum_const_zero,neg_zero]

def asLp (k : RareWeakPDETest) : EuclideanRealL2 :=
  (k.smooth.continuous.memLp_of_hasCompactSupport k.compact).toLp k.value

def negativeLaplacianAsLp (k : RareWeakPDETest) : EuclideanRealL2 :=
  (k.continuous_negativeLaplacian.memLp_of_hasCompactSupport k.hasCompactSupport_negativeLaplacian).toLp
    k.negativeLaplacian

end RareWeakPDETest

/-- The weak equation follows from the tested finite identities and the
separate limits of the linear, marked, and negligible terms. -/
theorem rare_weakPDE_test_of_iterated_limits
    (k : RareWeakPDETest) (L : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (u f : EuclideanRealL2) (h : Coordinates 4 → ℝ) (B : ℕ → Coordinates 4 → ℝ) (μ : ℝ)
    (aD aL aF aV aErr : ℕ × ℕ → ℝ) (aB : ℕ → ℕ × ℕ → ℝ) (tail : ℕ → ℝ)
    (hEq : ∀ᶠ p in rareIteratedLimit,
      aD p + aL p = aF p - (∑ i ∈ Finset.range p.1, aB i p) + aV p + aErr p)
    (hD : Tendsto aD rareIteratedLimit (𝓝 ⟪k.negativeLaplacianAsLp,u⟫_ℝ))
    (hL : Tendsto aL rareIteratedLimit (𝓝 ⟪k.asLp,L u⟫_ℝ))
    (hF : Tendsto aF rareIteratedLimit (𝓝 ⟪k.asLp,f⟫_ℝ))
    (hV : Tendsto aV rareIteratedLimit (𝓝 (∫ x, h x * k.value x * u x)))
    (hErr : Tendsto aErr rareIteratedLimit (𝓝 0))
    (hB₀ : Summable (fun i => μ * (∫ x, k.value x * B i x * u x)))
    (hB : ∀ i, Tendsto (aB i) rareIteratedLimit (𝓝 (μ * (∫ x, k.value x * B i x * u x))))
    (hTail₀ : Tendsto tail atTop (𝓝 0))
    (hTail : ∀ j₀ ε, 0 < ε → ∀ᶠ p in rareIteratedLimit,
      ‖∑ i ∈ Finset.Ico j₀ p.1, aB i p‖ ≤ tail j₀ + ε) :
    ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,L u⟫_ℝ - (∫ x, h x * k.value x * u x) +
      (∑' i, μ * (∫ x, k.value x * B i x * u x)) = ⟪k.asLp,f⟫_ℝ := by
  have hSum := tendsto_rare_added_sum aB _ tail hB₀ hB hTail₀ hTail
  have hRight := ((hF.sub hSum).add hV).add hErr
  have hRight' := hRight.congr' (hEq.mono fun _ he => he.symm)
  have h := tendsto_nhds_unique (hD.add hL) hRight'
  linarith only [h]

end FixedMass
