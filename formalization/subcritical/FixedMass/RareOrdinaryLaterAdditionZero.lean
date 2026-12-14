import FixedMass.RareCenteredLaterAdditionMorrey
import FixedMass.RareLocalZeroMultiplication

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareOrdinaryLaterAdditionUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem tendsto_rareCenteredLaterAddition_zero_of_windows
    (L : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (W : ℕ → ℕ → UnitTorusOperator)
    (y : ℕ → EuclideanRealL2) (a : ℕ → ℕ → Coordinates 4 → ℝ)
    (hTight : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop, (∫ x in (Metric.closedBall 0 M)ᶜ, (y n x)^2) < ε^2)
    (hA : ∀ i, ∃ C ≥ 0, ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖a i n x‖ ≤ C)
    (hZ : ∀ i M, ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∈ Metric.closedBall 0 M → a i n x = 0) :
    let A (i j n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
      ((((L n)^2 : ℝ)⁻¹ : ℂ) • @rareTransportOperator (L n) (hL₀ n) (W j n-W i n))
    (∀ i, ∀ᶠ n in atTop, ⇑(A i (i+1) n (y n)) =ᵐ[volume] (fun x ↦ a i n x*y n x)) →
    ∀ b j, Tendsto (fun n ↦ A b j n (y n)) atTop (𝓝 0) := by
  intro A hV b j
  let v (i n : ℕ) := A i (i+1) n (y n)
  have hv (i : ℕ) : Tendsto (v i) atTop (𝓝 0) := by
    obtain ⟨C,hC,hA'⟩ := hA i
    exact tendsto_rare_local_zero_multiplication_of_tight y (v i) (a i) hC hTight hA' (hZ i) (hV i)
  have hSum (j : ℕ) : Tendsto (fun n ↦ ∑ i ∈ Finset.range j,v i n) atTop (𝓝 0) := by
    have hh := tendsto_finset_sum (Finset.range j) (fun i _ ↦ hv i)
    simpa only [Finset.sum_const_zero] using hh
  have h₀ (j : ℕ) : Tendsto (fun n ↦ A 0 j n (y n)) atTop (𝓝 0) := by
    refine (hSum j).congr fun n ↦ ?_
    letI : Fact (0 < L n) := hL₀ n
    exact (rareCenteredScaledDifference_eq_sum (L n) (fun i ↦ W i n) j (y n)).symm
  have hs := (h₀ j).sub (h₀ b)
  rw [sub_self] at hs
  refine hs.congr fun n ↦ ?_
  letI : Fact (0 < L n) := hL₀ n
  have hMap (X Y : UnitTorusOperator) : rareTransportOperator (L n) (X-Y) =
      rareTransportOperator (L n) X - rareTransportOperator (L n) Y := by
    ext x : 1
    obtain ⟨p,rfl⟩ := (rareTorusRescaling (L n)).surjective x
    simp only [ContinuousLinearMap.sub_apply,rareTransportOperator_apply,map_sub]
  have hT : rareTransportOperator (L n) (W j n-W 0 n) -
      rareTransportOperator (L n) (W b n-W 0 n) = rareTransportOperator (L n) (W j n-W b n) := by
    rw [hMap,hMap,hMap]
    abel
  change rareCenteredRealize (_ • rareTransportOperator (L n) (W j n-W 0 n)) (y n) -
      rareCenteredRealize (_ • rareTransportOperator (L n) (W b n-W 0 n)) (y n) =
    rareCenteredRealize (_ • rareTransportOperator (L n) (W j n-W b n)) (y n)
  rw [← ContinuousLinearMap.sub_apply,← map_sub,← smul_sub,hT]

end FixedMass
