import FixedMass.PhysicalRareScreenedProbeStart
import FixedMass.PhysicalRareIndexedLinearProfiles

/-! The retained screened start has identically zero starting discrepancy
in the normalized test, on the same full physical sample. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3600000 in
theorem eventually_physicalRareReached_screened_start_error
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m α strength : ℝ} (hm : 0 < m) (hα : 0 < α)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (head : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n)
    (L r₀ ε stop T clamp C₀ : ℕ → ℝ)
    (hL₀ : ∀ n, 0 < L n) (hr₀ : ∀ n, 0 < r₀ n) (hClamp : ∀ n, 0 ≤ clamp n)
    {f k : C(Coordinates 4, ℝ)}
    (hfc : HasCompactSupport (f : Coordinates 4 → ℝ)) (hkc : HasCompactSupport (k : Coordinates 4 → ℝ)) :
    let R (n : ℕ) := r₀ n*Real.exp (T n)
    let hR (n : ℕ) := mul_pos (hr₀ n) (Real.exp_pos (T n))
    let start (n : ℕ) := max 0 (T n-20*Real.log (L n))
    let ρ (n : ℕ) := (L n)^(-(20:ℝ))*R n
    let hρ (n : ℕ) := mul_pos (Real.rpow_pos_of_pos (hL₀ n) _) (hR n)
    let U (n : ℕ) := clampedScreeningInitial (hClamp n) strength (ε n) (C₀ n)
      (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
    let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
    let Us (n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hHead n)
    let a := rareWeightedProbeNorm f*rareWeightedProbeNorm k
    let F (n : ℕ) (_ : Unit) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
      rarePhysicalOuterTestDefault (1/R n) f hfc
    let G (n : ℕ) (_ : Unit) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
      rarePhysicalOuterTestDefault (1/R n) k hkc
    let s (n : ℕ) := α*cutoffTime (r₀ n) (stop n)
    let hs (n : ℕ) := mul_pos hα (cutoffTime_pos (hr₀ n) (stop n))
    let S (n : ℕ) := s n/(R n)^2
    let hS (n : ℕ) := div_pos (hs n) (sq_pos_of_pos (hR n))
    let f₀ (n : ℕ) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
      unitCoarseDilatedHeatProfile (r := R n) (hS n) f f.continuous.measurable
        (f.continuous.integrable_of_hasCompactSupport hfc)
    let k₀ (n : ℕ) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
      unitCoarseDilatedHeatProfile (r := R n) (hS n) k k.continuous.measurable
        (k.continuous.integrable_of_hasCompactSupport hkc)
    let Y (n : ℕ) p := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ a⁻¹) (F n) (G n)
      (fun _ ↦ s n) (fun _ ↦ s n) (fun _ ↦ (hs n).le) (fun _ ↦ (hs n).le)
      (ordinaryEffectivePath hm (r₀ n) (Us n).operator (start n) p)
    let V (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘ (Us n).operator
    let Z (n : ℕ) p := (R n)⁻¹^2*centeredKernelStatistic (μ n)
      (physicalRareScreenedTensorPair 0 0 le_rfl le_rfl (f₀ n) (k₀ n) ∘ V n) p
    Tendsto (fun n ↦ 1/R n) atTop atTop →
    (∀ᶠ n in atTop, 0 ≤ T n-20*Real.log (L n)) →
    ∀ᶠ n in atTop, ∀ p, centeredKernelStatistic (μ n) (Y n) p = a⁻¹*Z n p := by
  intro R hR start ρ hρ U μ Us a F G s hs S hS f₀ k₀ Y V Z hPeriod hBranch
  filter_upwards [hBranch,eventually_compactSupport_subset_rareCenteredOpenCell hPeriod hfc,
    eventually_compactSupport_subset_rareCenteredOpenCell hPeriod hkc] with n hn hF hK
  intro p
  letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
  have h := physicalNonlinearPoint_screened_initialClock (r₀ := r₀ n) (u := T n) (hL₀ n)
  have hAt : Real.exp (start n)*r₀ n = ρ n := by
    rw [mul_comm]
    simpa only [start,max_eq_right hn,ρ,R] using h
  have hEq := physicalRareScreened_probe_start_eq (stop := stop n) (μ n) hm hα (hR n) (hr₀ n) (hρ n) hAt (Us n)
    (a⁻¹) hfc hkc hF hK p
  simpa only [Y,Z,F,G,rarePhysicalOuterTestDefault_eq _ _ hF,rarePhysicalOuterTestDefault_eq _ _ hK] using hEq

end FixedMass
