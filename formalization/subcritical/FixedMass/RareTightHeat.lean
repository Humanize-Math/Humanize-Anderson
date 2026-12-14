import FixedMass.RareGlobalHeat

/-! Strong heat convergence for weakly convergent inputs with uniformly
small Euclidean L² tails. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

def rareL2Cutoff {E : Set (Coordinates 4)} (hE : MeasurableSet E) (u : EuclideanRealL2) :
    EuclideanRealL2 :=
  ((Lp.memLp u).indicator hE).toLp (E.indicator u)

theorem rareL2Cutoff_coe {E : Set (Coordinates 4)} (hE : MeasurableSet E) (u : EuclideanRealL2) :
    ⇑(rareL2Cutoff hE u) =ᵐ[(volume : Measure (Coordinates 4))] E.indicator u :=
  MemLp.coeFn_toLp _

theorem rareL2Cutoff_norm_le {E : Set (Coordinates 4)} (hE : MeasurableSet E) (u : EuclideanRealL2) :
    ‖rareL2Cutoff hE u‖ ≤ ‖u‖ := by
  have h : ‖rareL2Cutoff hE u‖ ^ (2 : ℕ) ≤ ‖u‖ ^ (2 : ℕ) := by
    rw [← rareL2_integral_sq,← rareL2_integral_sq]
    have hInt := rareEuclideanL2_integrable_sq u
    refine integral_mono_ae (rareEuclideanL2_integrable_sq (rareL2Cutoff hE u)) hInt ?_
    filter_upwards [rareL2Cutoff_coe hE u] with x hx
    rw [hx]
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]
    · rw [indicator_of_not_mem h,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
  exact le_of_not_gt fun h' => (not_lt_of_ge h) (pow_lt_pow_left₀ h' (norm_nonneg _) (by decide))

theorem rareL2Cutoff_sub_sq {E : Set (Coordinates 4)} (hE : MeasurableSet E) (u : EuclideanRealL2) :
    ‖rareL2Cutoff hE u-u‖ ^ (2 : ℕ) = ∫ x in Eᶜ, u x ^ (2 : ℕ) := by
  rw [← rareL2_integral_sq,← integral_indicator hE.compl]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (rareL2Cutoff hE u) u,rareL2Cutoff_coe hE u] with x hx hy
  change ((rareL2Cutoff hE u-u) x) ^ (2 : ℕ) = _
  rw [hx,Pi.sub_apply,hy]
  by_cases h : x ∈ E
  · rw [indicator_of_mem h,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),
      indicator_of_not_mem (show x ∉ Eᶜ from not_not.mpr h)]
  · rw [indicator_of_not_mem h,zero_sub,neg_sq,indicator_of_mem (show x ∈ Eᶜ from h)]

theorem rareL2Cutoff_inner {E : Set (Coordinates 4)} (hE : MeasurableSet E) (u v : EuclideanRealL2) :
    ⟪v,rareL2Cutoff hE u⟫_ℝ = ⟪rareL2Cutoff hE v,u⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rareL2Cutoff_coe hE u,rareL2Cutoff_coe hE v] with x hx hy
  change ⟪v x,rareL2Cutoff hE u x⟫_ℝ = ⟪rareL2Cutoff hE v x,u x⟫_ℝ
  rw [hx,hy]
  by_cases h : x ∈ E
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_not_mem h,inner_zero_right,inner_zero_left]

theorem rareL2Cutoff_ae_support {E : Set (Coordinates 4)} (hE : MeasurableSet E) (u : EuclideanRealL2) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ E → rareL2Cutoff hE u x = 0 := by
  filter_upwards [rareL2Cutoff_coe hE u] with x hx h
  rw [hx,indicator_of_not_mem h]

private theorem rareTightApproximation
    (u : ℕ → EuclideanRealL2) (f : EuclideanRealL2)
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℝ), let E := Metric.closedBall (0 : Coordinates 4) R
      let hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
      ‖rareL2Cutoff hE f-f‖ < ε ∧ ∀ᶠ n in atTop, ‖rareL2Cutoff hE (u n)-u n‖ < ε := by
  obtain ⟨R,hR⟩ := hTight ε hε
  obtain ⟨a,ha⟩ := ((tendsto_rareL2_square_tail f R).eventually
    (gt_mem_nhds (sq_pos_of_pos hε))).exists
  let E := Metric.closedBall (0 : Coordinates 4) (R+a)
  let hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  let D := Metric.closedBall (0 : Coordinates 4) R
  have hDE : D ⊆ E := Metric.closedBall_subset_closedBall (by
    linarith only [Nat.cast_nonneg (α := ℝ) a])
  have hSub (g : EuclideanRealL2) :
      (∫ x in Eᶜ, g x ^ (2 : ℕ)) ≤ ∫ x in Dᶜ, g x ^ (2 : ℕ) :=
    integral_mono_measure (Measure.restrict_mono (compl_subset_compl.mpr hDE) le_rfl)
      (.of_forall fun _ => sq_nonneg _) (rareEuclideanL2_integrable_sq g).restrict
  have hDec (g : EuclideanRealL2) (h : (∫ x in Eᶜ, g x ^ (2 : ℕ)) < ε ^ 2) :
      ‖rareL2Cutoff hE g-g‖ < ε := by
    rw [← rareL2Cutoff_sub_sq hE g] at h
    exact lt_of_not_ge fun h' => (not_lt_of_ge (pow_le_pow_left₀ hε.le h' 2)) h
  refine ⟨R+a,hDec f ha,?_⟩
  filter_upwards [hR] with n hn
  exact hDec (u n) ((hSub _).trans_lt hn)

/-- After restricting the weakly convergent inputs to a compact ball,
the actual heat estimates remove both restrictions using the tail modulus. -/
theorem tendsto_rareCenteredHeat_strong_of_tight_weak
    (L s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ n, 0 < s n) {t : ℝ} (ht : 0 < t)
    (hL : Tendsto L atTop atTop) (hs : Tendsto s atTop (𝓝 t))
    (u : ℕ → EuclideanRealL2) (f : EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2) :
    Tendsto (fun n => @centeredTorusOperator (L n) (hL₀ n)
      (@rareTorusRealHeat (L n) (hL₀ n) (s n) (hs₀ n).le) (u n)) atTop (𝓝 (rareEuclideanHeat ht f)) := by
  let P (n : ℕ) := @centeredTorusOperator (L n) (hL₀ n)
    (@rareTorusRealHeat (L n) (hL₀ n) (s n) (hs₀ n).le)
  let H := rareEuclideanHeat ht
  have hP (n : ℕ) : ‖P n‖ ≤ 1 := by
    letI : Fact (0 < L n) := hL₀ n
    exact (centeredTorusOperator_norm_le _).trans (rareTorusRealHeat_norm_le (s n) (hs₀ n).le)
  have hH : ‖H‖ ≤ 1 := rareEuclideanHeat_norm_le ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε₃ : 0 < ε/3 := by positivity
  obtain ⟨R,hf,hR⟩ := rareTightApproximation u f hTight hε₃
  let E := Metric.closedBall (0 : Coordinates 4) R
  let hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  let v (n : ℕ) := rareL2Cutoff hE (u n)
  let g := rareL2Cutoff hE f
  have hv (n : ℕ) : ‖v n‖ ≤ B := (rareL2Cutoff_norm_le hE (u n)).trans (hU n)
  have hvWeak (q : EuclideanRealL2) : Tendsto (fun n => ⟪q,v n⟫_ℝ) atTop (𝓝 ⟪q,g⟫_ℝ) := by
    simpa only [v,g,rareL2Cutoff_inner] using hWeak (rareL2Cutoff hE q)
  have hLim := tendsto_rareCenteredHeat_strong_of_compact_weak L s hL₀ hs₀ ht hL hs v g hB hv hvWeak
    (fun n => rareL2Cutoff_ae_support hE (u n)) (rareL2Cutoff_ae_support hE f)
  filter_upwards [hR,((Metric.tendsto_nhds.mp hLim) (ε/3) hε₃)] with n hn hn'
  have h₁ : dist (P n (u n)) (P n (v n)) ≤ ‖v n-u n‖ := by
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact ((P n).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hP n) (norm_nonneg (v n-u n))).trans_eq
      (one_mul _))
  have h₂ : dist (H g) (H f) ≤ ‖g-f‖ := by
    rw [dist_eq_norm,← map_sub]
    exact (H.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hH (norm_nonneg (g-f))).trans_eq
      (one_mul _))
  have hTri := dist_triangle (P n (u n)) (P n (v n)) (H f)
  have hTri' := dist_triangle (P n (v n)) (H g) (H f)
  change dist (P n (v n)) (H g) < ε/3 at hn'
  change ‖v n-u n‖ < ε/3 at hn
  change ‖g-f‖ < ε/3 at hf
  change dist (P n (u n)) (H f) < ε
  linarith only [h₁,h₂,hTri,hTri',hn,hn',hf]

end FixedMass
