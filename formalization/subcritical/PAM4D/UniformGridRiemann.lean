import PAM4D.Localization
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Uniform Riemann sums for compact families on the actual Lebesgue lattice cells. -/

open Filter Function MeasureTheory Finset Set
open scoped BigOperators Classical ENNReal Topology

noncomputable section
namespace PAM4D

def gridFrequencyBox (n : ℕ) (mesh R : ℝ) : Finset (Grid n) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(⌊R/mesh⌋₊:ℤ)) (⌊R/mesh⌋₊:ℤ))

theorem mem_gridFrequencyBox {n : ℕ} {mesh R : ℝ} (hmesh : 0 < mesh) (hR : 0 ≤ R) {k : Grid n} :
    k ∈ gridFrequencyBox n mesh R ↔ ‖gridPoint mesh k‖ ≤ R := by
  rw [gridFrequencyBox,Fintype.mem_piFinset,pi_norm_le_iff_of_nonneg hR]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc]
  have hD : 0 ≤ R/mesh := div_nonneg hR hmesh.le
  change (-(⌊R/mesh⌋₊:ℤ) ≤ k i ∧ k i ≤ (⌊R/mesh⌋₊:ℤ)) ↔ |mesh*(k i:ℝ)| ≤ R
  rw [abs_mul,abs_of_nonneg hmesh.le, mul_comm mesh,← le_div_iff₀ hmesh]
  have hCast : |(k i:ℝ)| = (Int.natAbs (k i):ℝ) := by rw [← Int.cast_abs,Int.cast_natAbs]
  rw [hCast,← Nat.le_floor_iff hD]
  omega

theorem gridFrequencyBox_nonempty (n : ℕ) {mesh R : ℝ} (hmesh : 0 < mesh) (hR : 0 ≤ R) :
    (gridFrequencyBox n mesh R).Nonempty := by
  refine ⟨0,(mem_gridFrequencyBox hmesh hR).mpr ?_⟩
  simpa only [gridPoint_zero,norm_zero] using hR

theorem gridFrequencyBox_neg_closed {n : ℕ} {mesh R : ℝ} (hmesh : 0 < mesh) (hR : 0 ≤ R) :
    ∀ k ∈ gridFrequencyBox n mesh R, -k ∈ gridFrequencyBox n mesh R := by
  intro k hk
  rw [mem_gridFrequencyBox hmesh hR] at hk ⊢
  have h : gridPoint mesh (-k) = -(gridPoint mesh k) := by funext i; simp [gridPoint]
  rwa [h,norm_neg]

theorem gridFrequencyBox_card (n : ℕ) (mesh R : ℝ) :
    (gridFrequencyBox n mesh R).card = (2*⌊R/mesh⌋₊+1)^n := by
  unfold gridFrequencyBox
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  omega

theorem gridFrequencyBox_period_density (n : ℕ) {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) :
    L⁻¹^n*((gridFrequencyBox n (2*Real.pi/L) R).card:ℝ) ≤ (R/Real.pi+1)^n := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hmesh : 0 < 2*Real.pi/L := div_pos (by positivity) hL₀
  have hN := Nat.floor_le (div_nonneg hR hmesh.le)
  have hN₀ : (⌊R/(2*Real.pi/L)⌋₊:ℝ) ≤ R*L/(2*Real.pi) := by
    calc
      (⌊R/(2*Real.pi/L)⌋₊:ℝ) ≤ R/(2*Real.pi/L) := hN
      _ = R*L/(2*Real.pi) := by field_simp [Real.pi_ne_zero,hL₀.ne']
  rw [gridFrequencyBox_card,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hL₀).mpr
  have hLin : 2*(R*L/(2*Real.pi)) = R/Real.pi*L := by field_simp [Real.pi_ne_zero]; ring
  nlinarith only [hN₀,hLin,hL]

def gridRiemannStep {n : ℕ} (mesh : ℝ) (f : Coordinates n → ℂ) (x : Coordinates n) : ℂ :=
  f (gridPoint mesh (gridIndex mesh x))

theorem gridRiemannStep_integrable_and_integral {n : ℕ} {mesh R : ℝ} (hmesh : 0 < mesh) (hR : 0 ≤ R)
    (f : Coordinates n → ℂ) (hF : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable (gridRiemannStep mesh f) ∧
      (∫ x, gridRiemannStep mesh f x) = ((mesh^n:ℝ):ℂ)*∑ k ∈ gridFrequencyBox n mesh R, f (gridPoint mesh k) := by
  let S := gridFrequencyBox n mesh R
  let A (k : Grid n) := (gridCell mesh k).indicator (fun _ : Coordinates n => f (gridPoint mesh k))
  have hA (k : Grid n) : Integrable (A k) := by
    rw [show A k = (gridCell mesh k).indicator (fun _ : Coordinates n => f (gridPoint mesh k)) from rfl,
      integrable_indicator_iff (measurable_gridCell hmesh k)]
    exact integrableOn_const.mpr (Or.inr (by rw [volume_gridCell hmesh]; exact ENNReal.ofReal_lt_top))
  have hEq (x : Coordinates n) : gridRiemannStep mesh f x = ∑ k ∈ S, A k x := by
    let k := gridIndex mesh x
    have hMem : x ∈ gridCell mesh k := rfl
    have hNot (j : Grid n) (hj : j ≠ k) : x ∉ gridCell mesh j := fun hj₀ => hj hj₀.symm
    by_cases hk : k ∈ S
    · rw [Finset.sum_eq_single_of_mem k hk (fun j _ hj => Set.indicator_of_not_mem (hNot j hj) _)]
      exact (Set.indicator_of_mem hMem _).symm
    · rw [Finset.sum_eq_zero (fun j hj => Set.indicator_of_not_mem (hNot j (by rintro rfl; exact hk hj)) _)]
      exact hF _ (lt_of_not_ge (fun h => hk ((mem_gridFrequencyBox hmesh hR).mpr h)))
  have hMass (k : Grid n) : (∫ x, A k x) = ((mesh^n:ℝ):ℂ)*f (gridPoint mesh k) := by
    rw [show (∫ x, A k x) = ∫ x in gridCell mesh k, f (gridPoint mesh k) from integral_indicator (measurable_gridCell hmesh k),
      setIntegral_const,measureReal_def,volume_gridCell hmesh,ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
  refine ⟨(integrable_finset_sum _ (fun k _ => hA k)).congr (.of_forall fun x => (hEq x).symm),?_⟩
  simp_rw [hEq]
  rw [integral_finset_sum _ (fun k _ => hA k),Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => hMass k

set_option maxHeartbeats 1300000 in
theorem uniform_gridRiemann_of_compact_support {U : Type*} [MetricSpace U] [CompactSpace U] {n : ℕ}
    (F : U → Coordinates n → ℂ) (hF : Continuous (uncurry F)) {R : ℝ} (hR : 0 ≤ R)
    (hSupp : ∀ u x, R < ‖x‖ → F u x = 0) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ mesh, 0 < mesh → mesh < η → ∀ u,
      ‖((mesh^n:ℝ):ℂ)*∑ k ∈ gridFrequencyBox n mesh R, F u (gridPoint mesh k) - ∫ x, F u x‖ < δ := by
  intro δ hδ
  let A := Metric.closedBall (0 : Coordinates n) (R+1)
  let B := Metric.closedBall (0 : Coordinates n) (R+2)
  have hA : IsCompact A := isCompact_closedBall _ _
  have hB : IsCompact B := isCompact_closedBall _ _
  let d := δ/(volume.real A+1)
  have hd : 0 < d := div_pos hδ (lt_add_of_le_of_pos measureReal_nonneg zero_lt_one)
  have hUC := (isCompact_univ.prod hB).uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨η,hη,hMod⟩ := Metric.uniformContinuousOn_iff.mp hUC d hd
  refine ⟨min 1 η,lt_min zero_lt_one hη,fun mesh hm hmη u => ?_⟩
  have hm₁ : mesh ≤ 1 := hmη.le.trans (min_le_left _ _)
  have hme : mesh < η := hmη.trans_le (min_le_right _ _)
  obtain ⟨hSInt,hSum⟩ := gridRiemannStep_integrable_and_integral hm hR (F u) (hSupp u)
  have hFu : Continuous (F u) := hF.comp (continuous_const.prodMk continuous_id)
  have hFi : Integrable (F u) := by
    apply hFu.integrable_of_hasCompactSupport
    apply (isCompact_closedBall (0 : Coordinates n) R).of_isClosed_subset (isClosed_tsupport (F u))
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => hx (hSupp u x h))
  let S := gridRiemannStep mesh (F u)
  have hOut (x : Coordinates n) (hx : x ∉ A) : S x-F u x = 0 := by
    have hA₀ : R+1 < ‖x‖ := by simpa only [A,Metric.mem_closedBall,dist_zero_right,not_le] using hx
    let y := gridPoint mesh (gridIndex mesh x)
    have hD : ‖x-y‖ ≤ mesh := norm_sub_gridPoint_le hm rfl
    have hy : R < ‖y‖ := by
      have h := (norm_add_le (x-y) y)
      rw [sub_add_cancel] at h
      linarith only [h,hD,hA₀,hm₁]
    exact sub_eq_zero.mpr ((hSupp u y hy).trans (hSupp u x (by linarith only [hA₀])).symm)
  have hIn (x : Coordinates n) (hx : x ∈ A) : ‖S x-F u x‖ ≤ d := by
    let y := gridPoint mesh (gridIndex mesh x)
    have hD : ‖x-y‖ ≤ mesh := norm_sub_gridPoint_le hm rfl
    have hD' : dist x y < η := by rw [dist_eq_norm]; exact hD.trans_lt hme
    have hx₀ : ‖x‖ ≤ R+1 := by simpa only [A,Metric.mem_closedBall,dist_zero_right] using hx
    have hy₀ : ‖y‖ ≤ R+2 := by
      have h := norm_add_le (y-x) x
      rw [sub_add_cancel,norm_sub_rev] at h
      linarith only [h,hD,hx₀,hm₁]
    have hxB : (u,x) ∈ (Set.univ : Set U) ×ˢ B := ⟨mem_univ _,by
      rw [Metric.mem_closedBall,dist_zero_right]; linarith only [hx₀]⟩
    have hyB : (u,y) ∈ (Set.univ : Set U) ×ˢ B := ⟨mem_univ _,by
      rw [Metric.mem_closedBall,dist_zero_right]; exact hy₀⟩
    have hDist : dist (u,x) (u,y) < η := by rw [Prod.dist_eq,dist_self]; exact max_lt hη hD'
    have hC := hMod _ hxB _ hyB hDist
    change ‖F u y-F u x‖ ≤ d
    rw [norm_sub_rev,← dist_eq_norm]
    exact hC.le
  have hCut (x : Coordinates n) : S x-F u x = A.indicator (fun x => S x-F u x) x := by
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_not_mem h,hOut x h]
  rw [← hSum,← integral_sub hSInt hFi]
  change ‖∫ x, S x-F u x‖ < δ
  rw [show (∫ x, S x-F u x) = ∫ x, A.indicator (fun x => S x-F u x) x from
    integral_congr_ae (.of_forall hCut)]
  rw [integral_indicator hA.measurableSet]
  calc
    _ ≤ ∫ x in A, ‖S x-F u x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in A, d := integral_mono_ae (hSInt.sub hFi).norm.integrableOn
      (integrableOn_const.mpr (Or.inr hA.measure_lt_top)) ((ae_restrict_mem hA.measurableSet).mono hIn)
    _ < δ := by
      rw [setIntegral_const,smul_eq_mul]
      have h := div_mul_cancel₀ δ (ne_of_gt (show 0 < volume.real A+1 by positivity))
      change d*(volume.real A+1) = δ at h
      nlinarith only [h,hd]

end PAM4D
