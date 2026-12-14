import FixedMass.PhysicalGeneratorAnchoredTransport
import FixedMass.PhysicalGeneratorBound

/-! Source bounds in logarithmic time for the fixed screened potential.
The clock change supplies the factor e^{(4-2k)(b-s)}. -/

open Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem cutoffTime_eq_clockRadius_sq (r₀ s : ℝ) :
    cutoffTime r₀ s = (Real.exp s*r₀)^2 := by
  unfold cutoffTime
  rw [mul_pow,← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat,mul_comm]

theorem clockRadius_div {r₀ : ℝ} (hr : 0 < r₀) (a b : ℝ) :
    (Real.exp b*r₀)/(Real.exp a*r₀) = Real.exp (b-a) := by
  rw [Real.exp_sub]
  field_simp [hr.ne',Real.exp_ne_zero] <;> ring

set_option maxHeartbeats 1300000 in
theorem exists_generator_anchored_clock_bound {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1/4)
    (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ M : ℝ}, 0 ≤ m → ∀ (hr₀ : 0 < r₀) {s b : ℝ}, s < b → Real.exp s*r₀ ≤ 1 → 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let r := Real.exp s*r₀
      let R := Real.exp b*r₀
      let ta := mul_pos hα (sq_pos_of_pos (mul_pos (Real.exp_pos s) hr₀))
      let tb := mul_pos hα (sq_pos_of_pos (mul_pos (Real.exp_pos b) hr₀))
      let H := cutoffHeatLog m hr₀ s
      let S (i : Fin k) := ordinaryGeneratorSlots V H i
      let q := physicalArityProfile P ta V r 8
      (∀ {J : Type} [Fintype J] a x,
        physicalHeatCumulant P ta (fun _ : J ↦ V) ((a+·) ∘ x) =
          physicalHeatCumulant P ta (fun _ : J ↦ V) x) →
      (∀ i a x, physicalHeatCumulant P ta (S i) ((a+·) ∘ x) = physicalHeatCumulant P ta (S i) x) →
      (∀ i a x, physicalHeatCumulant P tb (S i) ((a+·) ∘ x) = physicalHeatCumulant P tb (S i) x) →
      aritySpatialScale R k * endpointAnchoredNorm R 8 (fun x ↦ ∑ i, physicalHeatCumulant P tb (S i) x) ≤
        ENNReal.ofReal (C * Real.exp (b-s)^(4-2*(k : ℤ))) *
          ∑ i : Fin k, ordinaryHierarchySlotSource i q := by
  obtain ⟨D,hD,hTransport⟩ := exists_generator_anchored_scaleTransport hα k e
  obtain ⟨A,hA,hSource⟩ := exists_generatorSlot_normalized_bound hα hα₁ 8
  refine ⟨D*A,mul_nonneg hD hA,?_⟩
  intro Ω _ P _ m r₀ M hm hr₀ s b hsb hr₁ hM V hV hB r R ta tb H S q hSta hGa hGb
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  have hRr : r < R := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hsb) hr₀
  let ta' := mul_pos hα (cutoffTime_pos hr₀ s)
  have he {J : Type} [Fintype J] (K : J → Ω → UnitTorusOperator) :
      physicalHeatCumulant P ta' K = physicalHeatCumulant P ta K :=
    physicalHeatCumulant_eq_of_time_eq P ta' ta (congrArg (α*·) (cutoffTime_eq_clockRadius_sq r₀ s)) K
  have hq (j : ℕ) : physicalArityProfile P ta' V r 8 j = q j := by
    dsimp only [physicalArityProfile,q]
    rw [he]
  have hSta' {J : Type} [Fintype J] (a : UnitTorus) (x : J × Bool → UnitTorus) :
      physicalHeatCumulant P ta' (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ta' (fun _ : J ↦ V) x := by
    rw [he]
    exact hSta a x
  have hSlot (i : Fin k) :
      aritySpatialScale r k * endpointAnchoredNorm r 8 (physicalHeatCumulant P ta (S i)) ≤
        ENNReal.ofReal A * ordinaryHierarchySlotSource i q := by
    have hh := @hSource Ω (Fin k) _ _ P _ m r₀ M hm hr₀ s hr₁ hM V i hV hB hSta'
    change aritySpatialScale r (Fintype.card (Fin k)) *
      endpointAnchoredNorm r 8 (physicalHeatCumulant P ta' (S i)) ≤
        ENNReal.ofReal A * ordinaryHierarchySlotSource i (physicalArityProfile P ta' V r 8) at hh
    rw [he,funext hq] at hh
    simpa only [Fintype.card_fin] using hh
  have hT := @hTransport Ω _ P _ r R M hr hRr hM V H hV hB hGa hGb
  change _ ≤ ENNReal.ofReal (D*(R/r)^(4-2*(k : ℤ))) * _ at hT
  rw [clockRadius_div hr₀ s b] at hT
  refine hT.trans ((mul_le_mul_left' (Finset.sum_le_sum fun i _ ↦ hSlot i) _).trans_eq ?_)
  rw [← Finset.mul_sum]
  let w := Real.exp (b-s)^(4-2*(k : ℤ))
  have hw : 0 ≤ w := zpow_nonneg (Real.exp_pos _).le _
  have hCoeff : ENNReal.ofReal (D*w) * ENNReal.ofReal A = ENNReal.ofReal ((D*A)*w) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hD hw)]
    congr 1
    ring
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) hCoeff)

end FixedMass

