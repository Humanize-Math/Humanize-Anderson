import PAM4D.WilsonMeanProjectionSource
import PAM4D.WilsonAnchoredMeanLimit

/-!
# Exact local mean mass and its weighted diagonal estimate
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 650000 in
theorem wilsonEndpointRelativeMass_eq_global {I : Type*} [Fintype I] {n : ℕ}
    (e : Fin (n + 1) ≃ I) (F : (I → T) → ℂ) (hF : Continuous F)
    (hFS : ∀ a z, F (fun j ↦ a + z j) = F z) :
    (L ^ 4 : ℝ) • (∫ z, wilsonEndpointRelativeProfile e F z) = ∫ z, F z := by
  let g (z : Fin (n + 1) → T) := F (z ∘ e.symm)
  have hg : Continuous g := hF.comp (continuous_pi fun j ↦ continuous_apply (e.symm j))
  have h : (∫ z, g z) = (L ^ 4 : ℝ) • ∫ z, wilsonEndpointRelativeProfile e F z :=
    stationaryKernel_anchored_mass L g
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun a z ↦ hFS a (z ∘ e.symm))
  have hVol := volume_measurePreserving_piCongrLeft (fun _ : I ↦ T) e
  have hEq : g = F ∘ MeasurableEquiv.piCongrLeft (fun _ : I ↦ T) e := by
    funext z
    apply congrArg F
    exact (funext (endpointArray_reindex_apply e z)).symm
  rw [← h, hEq]
  exact hVol.integral_comp' F

theorem wilsonEndpointRelativeMass_order_independent {I : Type*} [Fintype I] {n m : ℕ}
    (e : Fin (n + 1) ≃ I) (e' : Fin (m + 1) ≃ I) (F : (I → T) → ℂ) (hF : Continuous F)
    (hFS : ∀ a z, F (fun j ↦ a + z j) = F z) :
    (∫ z, wilsonEndpointRelativeProfile e F z) = ∫ z, wilsonEndpointRelativeProfile e' F z := by
  have hMass := (wilsonEndpointRelativeMass_eq_global e F hF hFS).trans
    (wilsonEndpointRelativeMass_eq_global e' F hF hFS).symm
  have hL : (L ^ 4 : ℝ) ≠ 0 := pow_ne_zero _ (Fact.out : 0 < L).ne'
  exact (smul_right_injective ℂ hL) hMass

set_option maxHeartbeats 850000 in
theorem wilsonEndpointMeanNorm_decompose (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r : ℝ} [Fact (0 < L)], 0 < r →
      ∀ (e e' : Fin 2 ≃ Fin 1 × Bool) (F : (Fin 1 × Bool → PAMTorus L) → ℂ),
        Continuous F → (∀ a z, F (fun j ↦ a + z j) = F z) →
        aritySpatialScale r 1 * endpointAnchoredNorm r p F ≤
          aritySpatialScale r 1 * wilsonProjectedEndpointNorm e r p (δ * r ^ 2) F +
          ENNReal.ofReal C * ENNReal.ofReal ‖r ^ 2 • ∫ z, wilsonEndpointRelativeProfile e' F z‖ := by
  obtain ⟨K,hK,hB⟩ := compactDiagonalProfile4_diameter_moment_log p
  let C := K * (1 + Real.sqrt (δ * Real.log (3 : ℝ))) ^ p
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro L r _ hr e e' F hF hFS
  let Z := Fin 1 → PAMTorus L
  let θ := δ * r ^ 2
  have hθ : 0 < θ := mul_pos hδ (sq_pos_of_pos hr)
  let f := wilsonEndpointRelativeProfile e F
  let b := ∫ z, f z
  let g := wilsonRelativeZeroMass θ f
  let a (z : Z) := b * (compactDiagonalProfile4 L θ z : ℂ)
  have hg : Continuous g := wilsonRelativeZeroMass_continuous hθ (wilsonEndpointRelativeProfile_continuous e hF)
  have ha : Continuous a :=
    continuous_const.mul (Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous hθ))
  have hEq : wilsonRelativeLift f = fun z ↦ wilsonRelativeLift g z + wilsonRelativeLift a z := by
    funext z
    change f _ = (f _ - a _) + a _
    exact (sub_add_cancel _ _).symm
  have hA : endpointAnchoredNorm r p (wilsonRelativeLift a) ≤ ENNReal.ofReal (C * ‖b‖) := by
    rw [endpointAnchoredNorm_relativeLift hr p ha.measurable ha]
    apply ENNReal.ofReal_le_ofReal
    have h : uvWeightedL1 volume (uvScaledExteriorWeight r p) a =
        ‖b‖ * (∫ z : Z, uvScaledExteriorWeight r p z * compactDiagonalProfile4 L θ z) := by
      unfold uvWeightedL1
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun z ↦ ?_
      simp only [a,norm_mul,Complex.norm_real,Real.norm_of_nonneg (compactDiagonalProfile4_nonneg _ _ _)]
      ring
    have hMoment := hB (n := 1) (L := L) hr hθ
    have hSqrt : Real.sqrt (θ * Real.log (1 + 2 : ℝ)) / r = Real.sqrt (δ * Real.log (3 : ℝ)) := by
      rw [show θ * Real.log (1 + 2 : ℝ) = r ^ 2 * (δ * Real.log (3 : ℝ)) by
          rw [show (1 + 2 : ℝ) = 3 by norm_num]; dsimp [θ]; ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, mul_div_cancel_left₀ _ hr.ne']
    rw [Nat.cast_one, hSqrt] at hMoment
    rw [h, mul_comm C]
    exact mul_le_mul_of_nonneg_left hMoment (norm_nonneg _)
  have hTriangle : endpointAnchoredNorm r p F ≤ wilsonProjectedEndpointNorm e r p θ F + ENNReal.ofReal (C * ‖b‖) := by
    have h1 : endpointAnchoredNorm r p (fun z ↦ wilsonRelativeLift g z + wilsonRelativeLift a z) ≤
        endpointAnchoredNorm r p (wilsonRelativeLift g) + endpointAnchoredNorm r p (wilsonRelativeLift a) :=
      endpointAnchoredNorm_add_le r p (wilsonRelativeLift_measurable hg.measurable)
    rw [← hEq, wilsonEndpointRelativeProfile_lift_eq e hFS, endpointAnchoredNorm_reindex 0 e r p F hF.measurable hFS] at h1
    exact h1.trans (add_le_add_left hA _)
  refine (mul_le_mul_left' hTriangle (aritySpatialScale r 1)).trans ?_
  rw [mul_add]
  apply add_le_add_left
  rw [wilsonMeanProjection_normalized_radius, ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_mul hC,
    norm_smul, Real.norm_of_nonneg (sq_nonneg _), ← wilsonEndpointRelativeMass_order_independent e e' F hF hFS]
  apply ENNReal.ofReal_le_ofReal
  change r ^ 2 * (C * ‖b‖) ≤ C * (r ^ 2 * ‖b‖)
  rw [mul_left_comm]

end PAM4D
