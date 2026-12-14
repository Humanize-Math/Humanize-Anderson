import FixedMass.RarePotentialTestPassage
import FixedMass.RareRoughProfileCompactTest
import FixedMass.RareRoughProfileCompactExterior
import FixedMass.RareApproximateIdentity

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem tendsto_rarePotential_test_pairing_on_selected_profiles
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1) (hη₀ : Tendsto η atTop (𝓝 0))
    {P Q q α β C Cpoly Ckernel γ Cweighted : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hLower : ∀ j, P*q^j ≤ η j) (hUpper : ∀ j, η j ≤ Q*q^j)
    (hα : 0 < α) (hα' : α < 1) (hβ : 0 < β) (hC : 0 ≤ C) (hCpoly : 0 ≤ Cpoly)
    (hCkernel : 0 ≤ Ckernel) (hγ : 0 < γ) (hCweighted : 0 ≤ Cweighted) (n : ℕ)
    (T : ℕ → Coordinates 4 × Coordinates 4 → ℂ) (S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hT : ∀ j, Measurable (T j))
    (hApply : ∀ j (k : EuclideanRealL2), ⇑(S j k) =ᵐ[volume] (fun x ↦ (∫ y,T j (x,y)*(k y:ℂ)).re))
    (hDecay : ∀ j x y, ‖T j (x,y)‖ ≤ Ckernel*(η j)⁻¹^6*Real.exp (-(γ*(dist x y/η j))))
    (hPoly : ∀ (j : ℕ), ∀ Q : Finset (Fin 4 → ℤ),
      let R := ((j:ℝ)+1)^2+η j
      let F x y := (η j)^6*(1+dist x y/η j)^16*‖T j (x,y)‖
      (∀ i ∈ Q, ‖rareRoughLatticePoint (η j) i‖ ≤ R) →
        (∑ i ∈ Q, (rareRoughCellLimitSupremum (η j) F (rareRoughLatticePoint (η j) i))^2) ≤
          Cpoly*(physicalRoughPolyLog (η j) R)^4)
    (u h : EuclideanRealL2) (k : RareWeakPDETest)
    (hRate : ∀ t > 0, ‖rareEuclideanHeatAtTime t u-u‖ ≤ C*t^β) :
    let H (j : ℕ) := rareEuclideanHeatAtTime (α*(η j)^2)
    (∀ (j : ℕ) (w : EuclideanRealL2) (v : Coordinates 4 → ℝ) (A : ℝ),
      Continuous v → HasCompactSupport v → ⇑w =ᵐ[volume] v → 0 ≤ A →
      (∀ x, (1+‖x‖)^12*‖v x‖ ≤ A) →
      ‖⟪S j k.asLp,w⟫_ℝ - (∫ x,h x*(H j k.asLp x*H j w x))‖ ≤
        Cweighted*(η j)^2*((j:ℝ)+1)^n*A) →
    Tendsto (fun j ↦ ⟪S j k.asLp,rareEuclideanHeatAtTime ((1-α)*(η j)^2) u⟫_ℝ)
      atTop (𝓝 (∫ x,h x*(k.value x*u x))) := by
  intro H hApprox
  obtain ⟨B,hB,hTest⟩ := exists_rareRoughProfile_compact_test_bound η hη hη₁ hP hq hq₁ hLower
    hCpoly hCkernel hγ T S hT hApply hDecay hPoly k
  obtain ⟨R,hR⟩ := k.compact.isBounded.subset_closedBall (0:Coordinates 4)
  let R₀ := max 0 R
  have hR₀ : 0 ≤ R₀ := le_max_left _ _
  have hk (x : Coordinates 4) (hx : x ∉ closedBall (0:Coordinates 4) R₀) : k.value x = 0 := by
    by_contra hn
    exact hx (closedBall_subset_closedBall (le_max_right _ _) (hR (subset_tsupport _ hn)))
  obtain ⟨Ctail,hCtail,hTail⟩ := exists_rareRoughProfile_compact_source_exterior hCkernel hγ hR₀ k hk
  let χ : ContDiffBump (0:Coordinates 4) :=
    ⟨R₀+1,R₀+2,by linarith only [hR₀],by linarith⟩
  let E := closedBall (0:Coordinates 4) (R₀+1)
  have hE : MeasurableSet E := isClosed_closedBall.measurableSet
  have hχ : Continuous (χ : Coordinates 4 → ℝ) := χ.continuous
  have hχc : HasCompactSupport (χ : Coordinates 4 → ℝ) := χ.hasCompactSupport
  have hkχ (x : Coordinates 4) : χ x*k.value x = k.value x := by
    by_cases hx : x ∈ E
    · rw [χ.one_of_mem_closedBall hx,one_mul]
    · have h₀ : k.value x = 0 := hk x (fun hr ↦
        hx (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) hr))
      rw [h₀,mul_zero]
  have hTail' (j : ℕ) : ‖rareL2Cutoff hE.compl (S j k.asLp)‖ ≤
      Ctail*(η j)⁻¹^6*Real.exp (-((γ/2)/(η j))) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [rareL2Cutoff_norm_sq]
    have ht := hTail (hη j) (hη₁ j) (T j) (S j k.asLp) (hT j) (hDecay j) (hApply j k.asLp)
      (by norm_num : (0:ℝ) < 1)
    rw [show γ*1/(2*η j) = (γ/2)/(η j) by ring] at ht
    exact ht
  apply tendsto_rarePotential_test_pairing_of_weighted_approximation η hη hη₁ hη₀ hQ hq hq₁ hUpper
    hα hα' hβ hC hB hCtail (half_pos hγ) hCweighted n S u h k χ hχ hχc
    (fun x ↦ χ.nonneg) (fun x ↦ χ.le_one) hE (fun x hx ↦ χ.one_of_mem_closedBall hx) hkχ hRate hTest hTail'
  intro j A hA hBound
  let g := rareEuclideanHeatAtTime (η j) u
  let v (x : Coordinates 4) := χ x*rareEuclideanHeatFn (η j) u x
  let M := rareEuclideanCutoffMultiplication χ hχ.measurable (fun x ↦ χ.nonneg) (fun x ↦ χ.le_one)
  change ‖⟪S j k.asLp,M g⟫_ℝ- (∫ x,h x*(H j k.asLp x*H j (M g) x))‖ ≤ _
  have hgc : ⇑g =ᵐ[volume] rareEuclideanHeatFn (η j) u := by
    dsimp only [g,rareEuclideanHeatAtTime]
    rw [dif_pos (hη j)]
    exact rareEuclideanHeat_coe (hη j) u
  have hv : ⇑(M g) =ᵐ[volume] v :=
    (rareEuclideanCutoffMultiplication_coe _ hχ.measurable _ _ g).trans (hgc.mono fun _ hx ↦ by
      dsimp only [v]
      rw [hx])
  have hvC : Continuous v := hχ.mul (rareEuclideanHeatFn_continuous (hη j) u)
  have hvS : HasCompactSupport v := by
    apply hχc.mono
    intro x hx hZero
    exact hx (by dsimp only [v]; rw [hZero,zero_mul])
  exact hApprox j (M g) v A hvC hvS hv hA hBound

end FixedMass
