import FixedMass.ScreeningWeightGeometry

/-! Periodic cutoffs for the ball in the screened potential comparison. -/

open Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000

structure ScreeningComparisonCutoffs (z : UnitTorus) (R r K : ℝ) where
  cutoff : C(UnitTorus, ℂ)
  annulus : C(UnitTorus, ℂ)
  cutoff_smooth : ContDiff ℝ ∞ (fun x => cutoff (torusProjection4 1 x))
  annulus_smooth : ContDiff ℝ ∞ (fun x => annulus (torusProjection4 1 x))
  cutoff_real : ∀ x, conj (cutoff x) = cutoff x
  annulus_real : ∀ x, conj (annulus x) = annulus x
  cutoff_le_one : ∀ x, ‖cutoff x‖ ≤ 1
  annulus_le_one : ∀ x, ‖annulus x‖ ≤ 1
  cutoff_jet_bound : ∀ j x, ‖unitCutoffJet cutoff j 1 x‖ ≤ K / r
  annulus_jet_bound : ∀ j x, ‖unitCutoffJet annulus j 1 x‖ ≤ K / r
  cutoff_one : ∀ x ∈ Metric.closedBall z (R / (8 * Real.pi)), cutoff x = 1
  cutoff_zero : ∀ x ∉ Metric.closedBall z R, cutoff x = 0
  annulus_zero : ∀ x ∉ (Metric.closedBall z R \ Metric.closedBall z (R / (8 * Real.pi))),
    annulus x = 0 ∧ ∀ j, unitCutoffJet annulus j 1 x = 0
  annulus_plateau : ∀ j x, unitCutoffJet cutoff j 1 x ≠ 0 ∨ unitCutoffJet cutoff j 2 x ≠ 0 →
    annulus x = 1 ∧ unitCutoffJet annulus j 1 x = 0

theorem exists_screeningComparisonCutoffs :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : UnitTorus) {R r : ℝ}, 0 < r → r ≤ R →
      Nonempty (ScreeningComparisonCutoffs z R r K) := by
  obtain ⟨B,hB,hDeriv⟩ := smoothTransition_deriv_uniform_bound
  let M := 4 * (B * (2 * Real.pi * Real.sqrt 6))
  let K := 2 * M
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hK : 0 ≤ K := mul_nonneg zero_le_two hM
  refine ⟨K,hK,?_⟩
  intro z R r hr hR
  have hR₀ : 0 < R := hr.trans_le hR
  let ρ := R / 4
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let U := unitCubeCutoff z ρ 1 2
  let W := unitCubeCutoff z ρ 3 4
  let T := unitCubeCutoff z ρ 5 6
  let θ : C(UnitTorus, ℂ) := T * (1 - U)
  have hU := unitCubeCutoff_smooth z ρ 1 2
  have hW := unitCubeCutoff_smooth z ρ 3 4
  have hT := unitCubeCutoff_smooth z ρ 5 6
  have hθ : ContDiff ℝ ∞ (fun x => θ (torusProjection4 1 x)) := hT.mul (contDiff_const.sub hU)
  have hGrad {p q : ℝ} (hDiff : q - p = 1) (hq : 0 ≤ q) (hq' : q ≤ 6)
      (j : Fin 4) (x : UnitTorus) : ‖unitCutoffJet (unitCubeCutoff z ρ p q) j 1 x‖ ≤ M / r := by
    have hpq : p < q := sub_pos.mp (hDiff ▸ zero_lt_one)
    refine (norm_unitCubeCutoff_jet_le z hρ hpq hq hB hDeriv j x).trans ?_
    rw [hDiff,div_one]
    have hTop := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq')
      (by positivity : 0 ≤ 2 * Real.pi)) hB
    refine (div_le_div_of_nonneg_right hTop hρ.le).trans ?_
    calc
      _ = M / R := by dsimp only [ρ,M]; ring
      _ ≤ _ := div_le_div_of_nonneg_left hM hr hR
  have hGradU := hGrad (show (2 : ℝ) - 1 = 1 by norm_num) (by norm_num) (by norm_num)
  have hGradW := hGrad (show (4 : ℝ) - 3 = 1 by norm_num) (by norm_num) (by norm_num)
  have hGradT := hGrad (show (6 : ℝ) - 5 = 1 by norm_num) (by norm_num) (by norm_num)
  have hθProd (j : Fin 4) (x : UnitTorus) :
      unitCutoffJet θ j 1 x = T x * (-unitCutoffJet U j 1 x) + (1 - U x) * unitCutoffJet T j 1 x := by
    have h := unitCutoffJet_product T (1 - U) hT (contDiff_const.sub hU) j x
    rw [unitCutoffJet_one_sub U j 0 x] at h
    exact h
  have hNormU := unitCubeCutoff_defect_norm_le_one z ρ 1 2
  have hNormT := unitCubeCutoff_norm_le_one z ρ 5 6
  have hInner (x : UnitTorus) (hx : x ∈ Metric.closedBall z (R / (8 * Real.pi))) (j : Fin 4) :
      unitCutoffGauge z ρ x j < 1 := by
    have h := closedBall_subset_unitGaugeCube z hρ (by positivity : 0 ≤ R / (8 * Real.pi)) hx j
    have hBound : Real.pi ^ 2 * (R / (8 * Real.pi)) ^ 2 / ρ ^ 2 = 1 / 4 := by
      dsimp only [ρ]
      field_simp [Real.pi_ne_zero,hR₀.ne']
      ring
    exact h.trans_lt (by rw [hBound]; norm_num)
  have hOuter (x : UnitTorus) (hx : x ∉ Metric.closedBall z R) : ∃ j, 6 < unitCutoffGauge z ρ x j := by
    by_contra! h
    have hy := unitGaugeCube_subset_closedBall z hρ (by norm_num : (0 : ℝ) ≤ 6) h
    have hSix : Real.sqrt (6 : ℝ) ≤ 8 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have hRad := mul_le_mul_of_nonneg_left hSix hρ.le
    apply hx
    apply Metric.mem_closedBall.mpr
    have hd := Metric.mem_closedBall.mp hy
    dsimp only [ρ] at hRad hd
    linarith only [hRad,hd]
  refine ⟨{
    cutoff := W
    annulus := θ
    cutoff_smooth := hW
    annulus_smooth := hθ
    cutoff_real := unitCubeCutoff_real z ρ 3 4
    annulus_real := ?_
    cutoff_le_one := unitCubeCutoff_norm_le_one z ρ 3 4
    annulus_le_one := ?_
    cutoff_jet_bound := ?_
    annulus_jet_bound := ?_
    cutoff_one := ?_
    cutoff_zero := ?_
    annulus_zero := ?_
    annulus_plateau := ?_ }⟩
  · intro x
    change conj (T x * (1 - U x)) = T x * (1 - U x)
    rw [map_mul,map_sub,map_one,unitCubeCutoff_real,unitCubeCutoff_real]
  · intro x
    change ‖T x * (1 - U x)‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (hNormT x) (norm_nonneg _) (hNormU x)
  · intro j x
    exact (hGradW j x).trans (div_le_div_of_nonneg_right (by dsimp only [K]; linarith only [hM]) hr.le)
  · intro j x
    rw [hθProd]
    calc
      _ ≤ ‖T x * (-unitCutoffJet U j 1 x)‖ + ‖(1 - U x) * unitCutoffJet T j 1 x‖ := norm_add_le _ _
      _ ≤ M / r + M / r := by
        rw [norm_mul,norm_mul,norm_neg]
        exact add_le_add
          ((mul_le_of_le_one_left (norm_nonneg _) (hNormT x)).trans (hGradU j x))
          ((mul_le_of_le_one_left (norm_nonneg _) (hNormU x)).trans (hGradT j x))
      _ = K / r := by dsimp only [K]; ring
  · intro x hx
    exact unitCubeCutoff_one_of_mem z ρ (by norm_num) fun j => (hInner x hx j).le.trans (by norm_num)
  · intro x hx
    obtain ⟨j,hj⟩ := hOuter x hx
    exact unitCubeCutoff_zero_of_ge z ρ (by norm_num) (j := j) (by linarith only [hj])
  · intro x hx
    by_cases h : x ∈ Metric.closedBall z R
    · have h' : x ∈ Metric.closedBall z (R / (8 * Real.pi)) := by
        by_contra h'
        exact hx ⟨h,h'⟩
      have hOne : U x = 1 := unitCubeCutoff_one_of_mem z ρ (by norm_num) fun j => (hInner x h' j).le
      change T x * (1 - U x) = 0 ∧ _
      refine ⟨by rw [hOne,sub_self,mul_zero],fun j => ?_⟩
      rw [hθProd,hOne,sub_self,unitCubeCutoff_jet_zero_of_lt z ρ (by norm_num) j 0 x (hInner x h'),
        neg_zero,mul_zero,zero_mul,add_zero]
    · obtain ⟨j,hj⟩ := hOuter x h
      have hZero : T x = 0 := unitCubeCutoff_zero_of_ge z ρ (by norm_num) hj.le
      change T x * (1 - U x) = 0 ∧ _
      refine ⟨by rw [hZero,zero_mul],fun k => ?_⟩
      rw [hθProd,hZero,unitCubeCutoff_jet_zero_of_gt z ρ (by norm_num) k j 0 x hj,zero_mul,mul_zero,add_zero]
  · intro j x hx
    have hTop (k : Fin 4) : unitCutoffGauge z ρ x k ≤ 4 := by
      by_contra! h
      rw [unitCubeCutoff_jet_zero_of_gt z ρ (by norm_num) j k 0 x h,
        unitCubeCutoff_jet_zero_of_gt z ρ (by norm_num) j k 1 x h] at hx
      exact hx.elim (fun h => h rfl) (fun h => h rfl)
    have hBot : ∃ k, 3 ≤ unitCutoffGauge z ρ x k := by
      by_contra! h
      rw [unitCubeCutoff_jet_zero_of_lt z ρ (by norm_num) j 0 x h,
        unitCubeCutoff_jet_zero_of_lt z ρ (by norm_num) j 1 x h] at hx
      exact hx.elim (fun h => h rfl) (fun h => h rfl)
    obtain ⟨k,hk⟩ := hBot
    have hT₁ : T x = 1 := unitCubeCutoff_one_of_mem z ρ (by norm_num) fun i => (hTop i).trans (by norm_num)
    have hU₀ : U x = 0 := unitCubeCutoff_zero_of_ge z ρ (by norm_num) (j := k) (by linarith only [hk])
    refine ⟨?_,?_⟩
    · change T x * (1 - U x) = 1
      rw [hT₁,hU₀,sub_zero,mul_one]
    · rw [hθProd,unitCubeCutoff_jet_zero_of_lt z ρ (a := 5) (b := 6) (by norm_num) j 0 x
        (fun i => (hTop i).trans_lt (by norm_num)), unitCubeCutoff_jet_zero_of_gt z ρ
        (a := 1) (b := 2) (by norm_num) j k 0 x (by linarith only [hk]), neg_zero,mul_zero,mul_zero,add_zero]

end FixedMass
