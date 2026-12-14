import FixedMass.RareWeightedProbeFamily
import FixedMass.RareWeightedPotentialContinuity
import FixedMass.RareWeakLimitTesting

/-! The limiting weighted bound for a dense family of compact smooth
probes gives the bound needed in the actual weak equation. -/

open Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareWeightedProbeFamily

theorem exists_weighted_weakPDETest_bound (k : RareWeakPDETest) :
    ∃ A ≥ 0, ∀ x, (1+‖x‖)^12*‖k.value x‖ ≤ A := by
  let P (x : Coordinates 4) := (1+‖x‖)^12*k.value x
  have hP : Continuous P := ((continuous_const.add continuous_norm).pow _).mul k.smooth.continuous
  have hPc : HasCompactSupport P := by
    apply k.compact.mono
    intro x hx hZero
    exact hx (by simp [P,hZero])
  obtain ⟨A,hA⟩ := hPc.exists_bound_of_continuousOn hP.continuousOn
  let D := max A 0
  have hD : 0 ≤ D := le_max_right _ _
  refine ⟨D,hD,fun x ↦ ?_⟩
  have hEq : ‖P x‖ = (1+‖x‖)^12*‖k.value x‖ := by
      dsimp only [P]
      rw [norm_mul,Real.norm_of_nonneg (by positivity)]
  rw [← hEq]
  by_cases hx : x ∈ tsupport P
  · exact (hA x hx).trans (le_max_left _ _)
  · have hZero : P x = 0 := not_ne_iff.mp (fun hn ↦ hx (subset_tsupport _ hn))
    rw [hZero,norm_zero]
    exact hD

theorem weighted_profile_bound (d : RareWeightedProbeFamily)
    {t : ℝ} (ht : 0 < t) (h : EuclideanRealL2) (S : EuclideanRealL2 →L[ℝ] EuclideanRealL2) (C : ℝ) :
    let H := rareEuclideanHeatAtTime t
    let E (u v : EuclideanRealL2) := ⟪S u,v⟫_ℝ-(∫ x,h x*(H u x*H v x))
    (∀ R Q i j A B,
      (∀ z, (1+‖z‖)^12*‖d.test R i z‖ ≤ A) →
      (∀ z, (1+‖z‖)^12*‖d.test Q j z‖ ≤ B) →
      ‖E (d.asLp R i) (d.asLp Q j)‖ ≤ C*A*B) →
    ∀ (k : RareWeakPDETest) (A : ℝ), (∀ x, (1+‖x‖)^12*‖k.value x‖ ≤ A) →
      ∀ (v : EuclideanRealL2) (f : Coordinates 4 → ℝ) (B : ℝ),
        Continuous f → HasCompactSupport f → ⇑v =ᵐ[volume] f →
        (∀ z, (1+‖z‖)^12*‖f z‖ ≤ B) →
        ‖E k.asLp v‖ ≤ C*A*B := by
  intro H E hCountable k A hg v f B hf hFc hv hB
  let g : C(Coordinates 4, ℝ) := ⟨k.value,k.smooth.continuous⟩
  have hk : ⇑k.asLp =ᵐ[volume] g := MemLp.coeFn_toLp _
  exact d.limit_bound E (fun v ↦ continuous_rarePotential_weightedError_left ht h v S)
    (fun u ↦ continuous_rarePotential_weightedError_right ht h u S) C hCountable g ⟨f,hf⟩ k.compact hFc
    k.asLp v hk hv A B hg hB

end RareWeightedProbeFamily
end FixedMass
