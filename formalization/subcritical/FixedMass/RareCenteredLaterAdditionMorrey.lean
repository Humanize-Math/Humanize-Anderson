import FixedMass.RareLaterAdditionGeometricTotal
import FixedMass.RareRescaling
import FixedMass.RareHeatPolynomials

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareLaterAdditionDifferenceUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem rareTransportOperator_sub_here (L : ℝ) [Fact (0 < L)] (A B : UnitTorusOperator) :
    rareTransportOperator L (A-B) = rareTransportOperator L A - rareTransportOperator L B := by
  ext f : 1
  obtain ⟨g,rfl⟩ := (rareTorusRescaling L).surjective f
  simp only [ContinuousLinearMap.sub_apply,rareTransportOperator_apply,map_sub]

set_option maxHeartbeats 1300000 in
theorem rareCenteredScaledDifference_eq_sum
    (L : ℝ) [Fact (0 < L)] (W : ℕ → UnitTorusOperator) (j : ℕ) (u : EuclideanRealL2) :
    let A (i : ℕ) (V : UnitTorusOperator) :=
      rareCenteredRealize (((L^2 : ℝ)⁻¹ : ℂ) • rareTransportOperator L V) u
    A j (W j-W 0) = ∑ i ∈ Finset.range j, A i (W (i+1)-W i) := by
  intro A
  let F (i : ℕ) := A i (W i)
  have he (V Z : UnitTorusOperator) :
      rareCenteredRealize (((L^2 : ℝ)⁻¹ : ℂ) • rareTransportOperator L (V-Z)) u =
        rareCenteredRealize (((L^2 : ℝ)⁻¹ : ℂ) • rareTransportOperator L V) u -
          rareCenteredRealize (((L^2 : ℝ)⁻¹ : ℂ) • rareTransportOperator L Z) u := by
    rw [rareTransportOperator_sub_here,smul_sub,map_sub,ContinuousLinearMap.sub_apply]
  have h₀ : A j (W j-W 0) = F j-F 0 := he _ _
  have h (i : ℕ) : A i (W (i+1)-W i) = F (i+1)-F i := he _ _
  rw [h₀]
  simp only [h,Finset.sum_range_sub]

set_option maxHeartbeats 1300000 in
theorem exists_eventually_rareCenteredLaterAddition_morrey_norm
    {ι : Type*} {l : Filter ι} (L : ι → ℝ) (hL₀ : ∀ n, Fact (0 < L n))
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (W : ℕ → ι → UnitTorusOperator) (y : ι → EuclideanRealL2)
    {P Q q ω C : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hω : ω < 2) (hC : 0 ≤ C)
    (hLo : ∀ j, P*q^j ≤ η j) (hHi : ∀ j, η j ≤ Q*q^j) :
    let A (V : ι → UnitTorusOperator) (n : ι) := @rareCenteredRealize (L n) (hL₀ n)
      ((((L n)^2 : ℝ)⁻¹ : ℂ) • @rareTransportOperator (L n) (hL₀ n) (V n)) (y n)
    (∀ i ε, 0 < ε → ∀ᶠ n in l, ‖A (fun n ↦ W (i+1) n-W i n) n‖ ≤ C*(η i)^(ω-2)+ε) →
    ∃ B ≥ 0, ∀ j, ∀ᶠ n in l, ‖A (fun n ↦ W j n-W 0 n) n‖ ≤ B*(η j)^(ω-2) := by
  intro A hPiece
  obtain ⟨B,hB,hSum⟩ := exists_eventually_rareLaterAddition_total_morrey_norm η hη
    (fun i n ↦ A (fun n ↦ W (i+1) n-W i n) n) hP hQ hq hq₁ hω hC hLo hHi hPiece
  refine ⟨B,hB,fun j ↦ (hSum j).mono fun n hn ↦ ?_⟩
  letI : Fact (0 < L n) := hL₀ n
  exact (congrArg norm (rareCenteredScaledDifference_eq_sum (L n) (fun i ↦ W i n) j (y n))).le.trans hn

end FixedMass
