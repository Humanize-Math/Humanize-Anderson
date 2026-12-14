import FixedMass.PhysicalCoarsePeriodicHeatBounds

/-! Euclidean and periodized heat profiles of compactly supported
tests, with common Gaussian tails on the centered cube. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

def coarsePeriodicHeatProfile (L : ℝ) [Fact (0 < L)] (t : ℝ)
    (f : Coordinates 4 → ℝ) (x : PAMTorus L) : ℝ :=
  ∫ y, compactTorusHeat4 L t (x - torusProjection4 L y) * f y

def coarseEuclideanHeatProfile (t : ℝ) (f : Coordinates 4 → ℝ) (x : Coordinates 4) : ℝ :=
  ∫ y, euclideanHeat4 t (x-y) * f y

theorem measurable_coarsePeriodicHeatProfile (L : ℝ) [Fact (0 < L)] (t : ℝ)
    (f : Coordinates 4 → ℝ) (hf : Measurable f) : Measurable (coarsePeriodicHeatProfile L t f) := by
  have hπ := (torusProjection4_measurePreserving L).measurable
  have hG : Measurable (fun z : PAMTorus L × Coordinates 4 ↦
      compactTorusHeat4 L t (z.1-torusProjection4 L z.2) * f z.2) :=
    ((compactTorusHeat4_measurable L t).comp (measurable_fst.sub (hπ.comp measurable_snd))).mul
      (hf.comp measurable_snd)
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private theorem coarseProjection_norm_le (L : ℝ) [Fact (0 < L)] (x : Coordinates 4) :
    ‖torusProjection4 L x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j ↦ ?_
  have h : ‖(x j : AddCircle L)‖ ≤ ‖x j‖ := QuotientAddGroup.norm_mk_le_norm
  exact h.trans (norm_le_pi_norm x j)

theorem coarseProjection_norm_eq (L : ℝ) [Fact (0 < L)] (x : Coordinates 4)
    (hx : x ∈ centeredCoarsePeriodCell L) : ‖torusProjection4 L x‖ = ‖x‖ := by
  have hL : 0 < L := Fact.out
  apply le_antisymm (coarseProjection_norm_le L x)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  have hj := (mem_univ_pi.1 hx) j
  have hj' : |x j| ≤ L/2 := abs_le.mpr ⟨hj.1,hj.2.le⟩
  have hEq : ‖(x j : AddCircle L)‖ = |x j| := (AddCircle.norm_coe_eq_abs_iff L hL.ne').2
    (by simpa only [abs_of_pos hL] using hj')
  rw [Real.norm_eq_abs,← hEq]
  exact norm_le_pi_norm (torusProjection4 L x) j

theorem coarsePeriodicHeatProfile_projection (L : ℝ) [Fact (0 < L)] (t : ℝ)
    (f : Coordinates 4 → ℝ) (x : Coordinates 4) :
    coarsePeriodicHeatProfile L t f (torusProjection4 L x) =
      ∫ y, periodHeat4Real L t (x-y) * f y := by
  unfold coarsePeriodicHeatProfile
  simp_rw [← torusProjection4_sub,compactTorusHeat4_projection]

set_option maxHeartbeats 850000 in
theorem tendsto_coarsePeriodicHeatProfile_projection {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (L t : ι → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop) {s : ℝ} (hs : 0 < s)
    (ht : Tendsto t l (𝓝 s)) (f : Coordinates 4 → ℝ) (hf : Measurable f) (hfi : Integrable f)
    (x : Coordinates 4) :
    Tendsto (fun i ↦ letI : Fact (0 < L i) := ⟨hL₀ i⟩;
      coarsePeriodicHeatProfile (L i) (t i) f (torusProjection4 (L i) x)) l
      (𝓝 (coarseEuclideanHeatProfile s f x)) := by
  obtain ⟨B,hB,hGauss⟩ := exists_coarsePeriodic_heat_gaussian_bound_on_window (half_pos hs) (by positivity : 0 < 2*s)
  have hT : ∀ᶠ i in l, t i ∈ Icc (s/2) (2*s) := ht (Icc_mem_nhds (by linarith only [hs]) (by linarith only [hs]))
  let F (i : ι) (y : Coordinates 4) := periodHeat4Real (L i) (t i) (x-y) * f y
  have hF (i : ι) : Measurable (F i) :=
    ((periodHeat4Real_measurable (L i) (t i)).comp (measurable_const.sub measurable_id)).mul hf
  have hDom : ∀ᶠ i in l, ∀ᵐ y ∂(volume : Measure (Coordinates 4)), ‖F i y‖ ≤ B*‖f y‖ := by
    filter_upwards [hL.eventually_ge_atTop (2*Real.sqrt (2*s)),hT] with i hLi hTi
    letI : Fact (0 < L i) := ⟨hL₀ i⟩
    refine .of_forall fun y ↦ ?_
    have h := hGauss hLi hTi (torusProjection4 (L i) (x-y))
    rw [compactTorusHeat4_projection] at h
    dsimp only [F]
    rw [norm_mul,Real.norm_of_nonneg (periodHeat4Real_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right (h.trans (mul_le_of_le_one_right hB
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
      (norm_nonneg _)
  have h := tendsto_integral_filter_of_dominated_convergence (fun y ↦ B*‖f y‖)
    (.of_forall fun i ↦ (hF i).aestronglyMeasurable) hDom (hfi.norm.const_mul B)
    (.of_forall fun y ↦ (tendsto_coarsePeriodicHeat_moving_time L t hL hs ht (x-y)).mul_const (f y))
  refine h.congr (fun i ↦ ?_)
  letI : Fact (0 < L i) := ⟨hL₀ i⟩
  exact (coarsePeriodicHeatProfile_projection (L i) (t i) f x).symm

set_option maxHeartbeats 1000000 in
theorem exists_coarsePeriodicHeatProfile_gaussian_bound_on_window {τ T R : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (_hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L t : ℝ} [Fact (0 < L)], 2*Real.sqrt T ≤ L → t ∈ Icc τ T →
      ∀ (f : Coordinates 4 → ℝ), Measurable f → Integrable f →
      (∀ y, R < ‖y‖ → f y = 0) →
      ∀ x ∈ centeredCoarsePeriodCell L,
        |coarsePeriodicHeatProfile L t f (torusProjection4 L x)| ≤
          B * (∫ y, ‖f y‖) * Real.exp (-(‖x‖^2/(16*T))) := by
  obtain ⟨D,hD,hGauss⟩ := exists_coarsePeriodic_heat_gaussian_bound_on_window hτ hT
  let B := D * Real.exp (R^2/(8*T))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B,hB,?_⟩
  intro L t _ hL ht f hf hfi hSupp x hx
  let X := torusProjection4 L x
  let F (y : Coordinates 4) := compactTorusHeat4 L t (X-torusProjection4 L y) * f y
  let d := B*Real.exp (-(‖x‖^2/(16*T)))
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hF : Measurable F := ((compactTorusHeat4_measurable L t).comp
    (measurable_const.sub ((torusProjection4_measurePreserving L).measurable))).mul hf
  have hDom (y : Coordinates 4) : ‖F y‖ ≤ d*‖f y‖ := by
    by_cases h : R < ‖y‖
    · simp only [F,hSupp y h,mul_zero,norm_zero,le_refl]
    · let u := X-torusProjection4 L y
      have hU : ‖x‖ ≤ ‖u‖ + R := by
        have h := norm_add_le u (torusProjection4 L y)
        have hEq : u + torusProjection4 L y = X := sub_add_cancel _ _
        rw [hEq,coarseProjection_norm_eq L x hx] at h
        exact h.trans (add_le_add_left ((coarseProjection_norm_le L y).trans (not_lt.mp ‹¬ R < ‖y‖›)) _)
      have hSq : ‖x‖^2 ≤ 2*‖u‖^2 + 2*R^2 := by
        have h := pow_le_pow_left₀ (norm_nonneg x) hU 2
        nlinarith only [h,sq_nonneg (‖u‖-R)]
      have hExp : Real.exp (-(‖u‖^2/(8*T))) ≤ Real.exp (R^2/(8*T)) * Real.exp (-(‖x‖^2/(16*T))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hScaled : ‖x‖^2/(16*T) ≤ ‖u‖^2/(8*T)+R^2/(8*T) := by
          rw [← add_div]
          apply (div_le_div_iff₀ (by positivity : 0 < 16*T) (by positivity : 0 < 8*T)).mpr
          nlinarith only [mul_le_mul_of_nonneg_right hSq hT.le]
        linarith only [hScaled]
      dsimp only [F,d,B]
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 L t u from periodHeat4Real_nonneg _ _ _)]
      exact (mul_le_mul_of_nonneg_right
        ((hGauss hL ht u).trans (mul_le_mul_of_nonneg_left hExp hD)) (norm_nonneg (f y))).trans_eq
          (by ring)
  have hFI : Integrable F := (hfi.norm.const_mul d).mono' hF.aestronglyMeasurable (.of_forall hDom)
  change |∫ y, F y| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm F).trans ?_
  refine (integral_mono hFI.norm (hfi.norm.const_mul d) hDom).trans_eq ?_
  rw [integral_const_mul]
  dsimp only [d]
  ring

end FixedMass
