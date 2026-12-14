import FixedMass.PhysicalValidCumulantInterval
import FixedMass.PhysicalHigherCumulantAssembly
import FixedMass.OrdinaryCumulantHierarchyPower

/-! The screened ordinary higher hierarchy on each actual schedule
interval, with an explicit positive exponential clock rate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalValidHigherIntervalUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalValidHigherOrdinaryInterval_bound {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1/4)
    {k : ℕ} (hk : 3 ≤ k) (e : Fin k × Bool ≃ Fin ((2*k-1)+1))
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ δ ε B : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hδ : 0 < δ) (hε : 0 < ε) (hB : 0 ≤ B)
      (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
      {a b T g : ℝ} (hab : a ≤ b) (hbT : b ≤ T), 0 ≤ g →
      let μ := physicalScreeningProductLaw P L Q
      let U := physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)) Q
      let r (s : ℝ) := Real.exp s*r₀
      let ht (s : ℝ) := mul_pos hα (sq_pos_of_pos (mul_pos (Real.exp_pos s) hr))
      let V := ordinaryEffectivePath hm r₀ U.operator
      let F (s : ℝ) := physicalHeatCumulant μ (ht T) (fun _ : Fin k ↦ V s)
      let q (s : ℝ) := physicalArityProfile μ (ht s) (V s) (r s) 8
      r T ≤ 1 → (r b)^2 ≤ (1+δ/2)*(r a)^2 →
      (∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos a) hr) (3*δ) (U.operator ω)) →
      (∀ s ∈ Ioc a b, ∀ j, 1 ≤ j → j ≤ k+1 → q s j ≤ ENNReal.ofReal (A*g^j)) →
      aritySpatialScale (r T) k * endpointAnchoredNorm (r T) 8 (F b) ≤
        aritySpatialScale (r T) k * endpointAnchoredNorm (r T) 8 (F a) +
          ∫⁻ s in Ioc a b, ENNReal.ofReal (C*g^(k+1)*Real.exp (-(2*(k : ℝ)-4)*(T-s))) := by
  obtain ⟨D,hD,h⟩ := exists_physicalValidOrdinaryInterval_bound hα hα₁ k e
  let C₀ := (k : ℝ)*(A+((2^(k-1) : ℕ) : ℝ)*(A*A))
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨D*C₀,mul_nonneg hD hC₀,?_⟩
  intro Ω _ P _ φ W m r₀ δ ε B hm hr hδ hε hB strength counterterm L n Q a b T g hab hbT hg
    μ U r ht V F q hR hRatio hEntry hQ
  have hh := @h Ω _ P _ φ W m r₀ δ ε B hm hr hδ hε hB strength counterterm L n Q a b T hab hbT hR hRatio hEntry
  refine hh.trans (add_le_add_left ?_ _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
  have hq (j : ℕ) (hj₀ : 1 ≤ j) (hj₁ : j ≤ k+1) :
      q s j ≤ ENNReal.ofReal A * (ENNReal.ofReal g)^j := by
    rw [← ENNReal.ofReal_pow hg,← ENNReal.ofReal_mul hA]
    exact hQ s hs j hj₀ hj₁
  have hSource : (∑ i : Fin k, ordinaryHierarchySlotSource i (q s)) ≤ ENNReal.ofReal (C₀*g^(k+1)) := by
    have hh := ordinaryHierarchySlotSource_sum_le_of_arity_power k (q s) (ENNReal.ofReal A) (ENNReal.ofReal g) hq
    refine hh.trans_eq ?_
    rw [ENNReal.ofReal_mul hC₀,ENNReal.ofReal_pow hg]
    unfold C₀
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k),ENNReal.ofReal_add hA (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg (2^(k-1))),ENNReal.ofReal_mul hA,
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast, mul_assoc]
  rw [ordinaryHighOrder_clock_power hk]
  refine (mul_le_mul_left' hSource _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hD (Real.exp_pos _).le)]
  congr 1
  ring

end FixedMass


