import FixedMass.RareWeightedProfileExtension
import FixedMass.RareWeightedCoarseScales
import FixedMass.RareSelectedWeightedError

/-! The retained nonlinear estimates and the common Riesz profile give
the weighted estimate in the weak equation on the selected realization. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareWeightedProbeFamily

set_option maxHeartbeats 2300000 in
theorem exists_weighted_approximation_on_selected_samples (d : RareWeightedProbeFamily)
    (η t : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1) (ht : ∀ j, 0 < t j)
    {P q C : ℝ} (hP : 0 < P) (hq : 0 < q) (hC : 0 ≤ C) (hLo : ∀ j, P*q^j ≤ η j)
    (p : ℕ)
    (S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (W : ℕ → ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (h : EuclideanRealL2) (ρ : ℕ → ℕ → ℝ) (hρ : ∀ j, Tendsto (ρ j) atTop (𝓝 (η j)))
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ)
    (hG : ∀ j R Q i k, Tendsto (G j R Q i k) atTop
      (𝓝 ⟪rareLinearDiagonal (ht j) (t j) (d.asLp R i) (d.asLp Q k),h⟫_ℝ))
    (hStrong : ∀ j R i, Tendsto (fun n ↦ W j n (d.asLp R i)) atTop (𝓝 (S j (d.asLp R i))))
    (hError : ∀ᶠ j in atTop, ∀ R Q i k, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        ‖⟪W j n (d.asLp R i),d.asLp Q k⟫_ℝ-G j R Q i k n‖ ≤
          C*(ρ j n)^2*(1+|Real.log (ρ j n)|)^p*
            (rareWeightedProbeNorm (d.test R i)*rareWeightedProbeNorm (d.test Q k))+e n) :
    ∃ C' ≥ 0, ∀ k : RareWeakPDETest, ∃ A ≥ 0,
      ∀ (j : ℕ) (v : EuclideanRealL2) (f : Coordinates 4 → ℝ) (B : ℝ),
        Continuous f → HasCompactSupport f → ⇑v =ᵐ[volume] f → 0 ≤ B →
        (∀ x, (1+‖x‖)^12*‖f x‖ ≤ B) →
        let H := rareEuclideanHeatAtTime (t j)
        ‖⟪S j k.asLp,v⟫_ℝ-(∫ x,h x*(H k.asLp x*H v x))‖ ≤ C'*(η j)^2*((j:ℝ)+1)^p*A*B := by
  let H (j : ℕ) := rareEuclideanHeatAtTime (t j)
  let E (j : ℕ) (u v : EuclideanRealL2) := ‖⟪S j u,v⟫_ℝ-(∫ x,h x*(H j u x*H j v x))‖
  let D := C*(1+|Real.log P|+|Real.log q|)^p
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let Admissible (u v : EuclideanRealL2) (A B : ℝ) :=
    ∃ R Q i k, u = d.asLp R i ∧ v = d.asLp Q k ∧
      (∀ z, (1+‖z‖)^12*‖d.test R i z‖ ≤ A) ∧ (∀ z, (1+‖z‖)^12*‖d.test Q k z‖ ≤ B)
  have hFine : ∀ᶠ j in atTop, ∀ (u v : EuclideanRealL2) (A B : ℝ), Admissible u v A B → 0 ≤ A → 0 ≤ B →
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), (1+‖x‖)^12*‖u x‖ ≤ A) →
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), (1+‖x‖)^12*‖v x‖ ≤ B) →
      E j u v ≤ D*(η j)^2*((j:ℝ)+1)^p*A*B := by
    filter_upwards [hError] with j hj
    intro u v A B huv hA hB _ _
    obtain ⟨R,Q,i,k,rfl,rfl,hFA,hKB⟩ := huv
    let a := rareWeightedProbeNorm (d.test R i)
    let b := rareWeightedProbeNorm (d.test Q k)
    have ha : 0 ≤ a := rareWeightedProbeNorm_nonneg _ (d.compact R i)
    have hb : 0 ≤ b := rareWeightedProbeNorm_nonneg _ (d.compact Q k)
    have haA : a ≤ A := rareWeightedProbeNorm_le _ _ hFA
    have hbB : b ≤ B := rareWeightedProbeNorm_le _ _ hKB
    obtain ⟨e,he,hBound⟩ := hj R Q i k
    have hX := (hStrong j R i).inner (𝕜 := ℝ) (tendsto_const_nhds (x := d.asLp Q k))
    have hY := hG j R Q i k
    rw [rareLinearDiagonal_inner] at hY
    have hLocal := rare_selected_weightedError_of_endpoint_limits (hη j) (hη₁ j) hP hq hC
      (mul_nonneg ha hb) j p (hLo j) (ρ j) (fun n ↦ ⟪W j n (d.asLp R i),d.asLp Q k⟫_ℝ)
      (G j R Q i k) e (hρ j) hX hY he hBound
    refine hLocal.trans ?_
    change D*(η j)^2*((j:ℝ)+1)^p*(a*b) ≤ _
    rw [mul_assoc (D*(η j)^2*((j:ℝ)+1)^p) A B]
    exact mul_le_mul_of_nonneg_left (mul_le_mul haA hbB hb hA) (by positivity)
  obtain ⟨C',hC',hEvery⟩ := exists_weighted_coarseScales_extension η t hη ht p S h Admissible hD hFine
  refine ⟨C',hC',fun k ↦ ?_⟩
  obtain ⟨A,hA,hK⟩ := exists_weighted_weakPDETest_bound k
  refine ⟨A,hA,fun j v f B hf hFc hv hB hTest ↦ ?_⟩
  refine d.weighted_profile_bound (ht j) h (S j) (C'*(η j)^2*((j:ℝ)+1)^p) ?_
    k A hK v f B hf hFc hv hTest
  intro R Q i b F K hF hK'
  have hFa : 0 ≤ F := (by positivity : 0 ≤ (1+‖(0:Coordinates 4)‖)^12*‖d.test R i 0‖).trans (hF 0)
  have hKa : 0 ≤ K := (by positivity : 0 ≤ (1+‖(0:Coordinates 4)‖)^12*‖d.test Q b 0‖).trans (hK' 0)
  exact hEvery j (d.asLp R i) (d.asLp Q b) F K ⟨R,Q,i,b,rfl,rfl,hF,hK'⟩ hFa hKa
    ((d.coe_asLp R i).mono fun x hx ↦ by rw [hx]; exact hF x)
    ((d.coe_asLp Q b).mono fun x hx ↦ by rw [hx]; exact hK' x)

end RareWeightedProbeFamily
end FixedMass
