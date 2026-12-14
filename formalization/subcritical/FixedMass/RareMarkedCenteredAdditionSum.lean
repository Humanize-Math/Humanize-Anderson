import FixedMass.RareMarkedCellTail
import FixedMass.RareCenteredLaterAdditionMorrey
import FixedMass.RareMarkedActualAddition

/-! Summation of the individually marked-tested physical additions in
the order of limits of the rare weak equation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
namespace RareRayleighScales
noncomputable section

local instance rareMarkedCenteredAdditionSumUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2100000 in
/-- An eventual cell estimate at each fixed pair of scales controls the
whole finite marked sum. The exact centered potential difference uses the
same sequence of physical operators as all its increments. -/
theorem tendsto_centered_marked_laterAddition_of_piece_bounds_at_stage_radii (d : RareRayleighScales)
    {m α Q q ω C : ℝ} (hm : 0 < m) (hα : 0 < α) (hQ : 0 ≤ Q)
    (hq : 0 < q) (hq₁ : q < 1) (hω : 0 < ω) (hC : 0 ≤ C)
    (ηstep : ℕ → ℝ) (hηstep : ∀ i, 0 < ηstep i)
    (hScale : ∀ i, ηstep i ≤ Q*q^i) (A : ℕ → ℕ → UnitTorusOperator)
    (u : ℕ → EuclideanRealL2) (k : EuclideanRealL2) (b : ℕ → ℝ) :
    let W := d.centeredMarkedResponse hm hα A
    let B (i j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A j n-A i n)) (u n)
    let a (i : ℕ) (p : ℕ × ℕ) := ⟪W p k,B i (i+1) p.2⟫_ℝ
    (∀ i, Tendsto (a i) rareIteratedLimit (𝓝 (b i))) →
    (∀ j i, i < j → ∀ ε > 0, ∀ᶠ n in atTop, ‖a i (j,n)‖ ≤ C*(ηstep i)^ω+ε) →
    Summable b ∧ Tendsto (fun p : ℕ × ℕ => ⟪W p k,B 0 p.1 p.2⟫_ℝ)
      rareIteratedLimit (𝓝 (∑'i,b i)) := by
  intro W B a hPoint hPiece
  let ρ := q^ω
  let C₀ := (C+1)*Q^ω
  have hρ₀ : 0 ≤ ρ := Real.rpow_nonneg hq.le _
  have hρ₁ : ρ < 1 := Real.rpow_lt_one hq.le hq₁ hω
  have hC₀ : 0 ≤ C₀ := mul_nonneg (add_nonneg hC zero_le_one) (Real.rpow_nonneg hQ _)
  have hRatio (i : ℕ) : (ηstep i)^ω ≤ Q^ω*ρ^i := by
    have h := Real.rpow_le_rpow (hηstep i).le (hScale i) hω.le
    rw [Real.mul_rpow hQ (pow_nonneg hq.le _),← Real.rpow_pow_comm hq.le ω] at h
    exact h
  have hA : ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖a i p‖ ≤ C₀*ρ^i := by
    apply Filter.eventually_curry_iff.2
    refine .of_forall fun j => ?_
    have hEach (i : ℕ) (hi : i ∈ Finset.range j) :
        ∀ᶠ n in atTop, ‖a i (j,n)‖ ≤ C₀*ρ^i := by
      filter_upwards [hPiece j i (Finset.mem_range.mp hi) ((ηstep i)^ω) (Real.rpow_pos_of_pos (hηstep i) _)]
        with n hn
      calc
        _ ≤ C*(ηstep i)^ω+(ηstep i)^ω := hn
        _ = (C+1)*((ηstep i)^ω) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (hRatio i) (add_nonneg hC zero_le_one)).trans_eq (mul_assoc _ _ _).symm
    exact ((Filter.eventually_all_finset (Finset.range j)).2 hEach).mono
      fun n hn i hi => hn i (Finset.mem_range.mpr hi)
  obtain ⟨hSum,hLim⟩ := tendsto_rare_added_sum_of_geometric_bound a b hC₀ hρ₀ hρ₁ hPoint hA
  refine ⟨hSum,hLim.congr' (.of_forall fun p => ?_)⟩
  letI : Fact (0 < d.L p.2) := d.hL₀ p.2
  have hB : B 0 p.1 p.2 = ∑ i ∈ Finset.range p.1,B i (i+1) p.2 := by
    simpa only [B,baseline,Complex.ofReal_inv] using
      rareCenteredScaledDifference_eq_sum (d.L p.2) (fun i => A i p.2) p.1 (u p.2)
  change (∑ i ∈ Finset.range p.1,⟪W p k,B i (i+1) p.2⟫_ℝ) = ⟪W p k,B 0 p.1 p.2⟫_ℝ
  rw [hB,inner_sum]

end

theorem tendsto_centered_marked_laterAddition_of_piece_bounds (d : RareRayleighScales)
    {m α Q q ω C : ℝ} (hm : 0 < m) (hα : 0 < α) (hQ : 0 ≤ Q)
    (hq : 0 < q) (hq₁ : q < 1) (hω : 0 < ω) (hC : 0 ≤ C)
    (hScale : ∀ i, d.η i ≤ Q*q^i) (A : ℕ → ℕ → UnitTorusOperator)
    (u : ℕ → EuclideanRealL2) (k : EuclideanRealL2) (b : ℕ → ℝ) :
    let W := d.centeredMarkedResponse hm hα A
    let B (i j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A j n-A i n)) (u n)
    let a (i : ℕ) (p : ℕ × ℕ) := ⟪W p k,B i (i+1) p.2⟫_ℝ
    (∀ i, Tendsto (a i) rareIteratedLimit (𝓝 (b i))) →
    (∀ j i, i < j → ∀ ε > 0, ∀ᶠ n in atTop, ‖a i (j,n)‖ ≤ C*(d.η i)^ω+ε) →
    Summable b ∧ Tendsto (fun p : ℕ × ℕ => ⟪W p k,B 0 p.1 p.2⟫_ℝ)
      rareIteratedLimit (𝓝 (∑'i,b i)) :=
  d.tendsto_centered_marked_laterAddition_of_piece_bounds_at_stage_radii hm hα hQ hq hq₁ hω hC
    d.η d.hη₀ hScale A u k b
end RareRayleighScales
end FixedMass
