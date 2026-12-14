import FixedMass.PhysicalRareTensorStartIdentities
import FixedMass.PhysicalRareTestTimes
import FixedMass.PhysicalSmallThresholdPointIdentities

/-! On the screened branch the nonlinear telescope starts with the
centered screened linear statistic itself. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalMixedTensorUnit_same_at_eq_time {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s = t) (a : ℝ) (F G : Unit → C(UnitTorus, ℝ)) :
    physicalMixedHeatTensorFunctional (fun _ : Unit ↦ a) F G (fun _ ↦ s) (fun _ ↦ s)
      (fun _ ↦ hs) (fun _ ↦ hs) =
    physicalMixedHeatTensorFunctional (fun _ : Unit ↦ a) F G (fun _ ↦ t) (fun _ ↦ t)
      (fun _ ↦ ht) (fun _ ↦ ht) := by subst t; rfl

set_option maxHeartbeats 2600000 in
theorem physicalRareScreened_probe_start_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m R r₀ ρ α start stop : ℝ} (hm : 0 < m) (hα : 0 < α) (hR : 0 < R)
    (hr₀ : 0 < r₀) (hρ : 0 < ρ) (hAt : Real.exp start*r₀ = ρ) [Fact (0 < (1:ℝ)/R)]
    (U : ScreeningPotentialSection Ω) (a : ℝ)
    {f k : C(Coordinates 4, ℝ)}
    (hfc : HasCompactSupport (f : Coordinates 4 → ℝ)) (hkc : HasCompactSupport (k : Coordinates 4 → ℝ))
    (hFs : tsupport (f : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell (1/R))
    (hKs : tsupport (k : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell (1/R)) (p : Ω) :
    let s := α*cutoffTime r₀ stop
    let hs : 0 < s := mul_pos hα (cutoffTime_pos hr₀ stop)
    let T := s/R^2
    let ht : 0 < T := div_pos hs (sq_pos_of_pos hR)
    let F (_ : Unit) := rarePhysicalOuterTest (1/R) f.continuous hfc hFs
    let G (_ : Unit) := rarePhysicalOuterTest (1/R) k.continuous hkc hKs
    let f₀ := unitCoarseDilatedHeatProfile (r := R) ht f f.continuous.measurable
      (f.continuous.integrable_of_hasCompactSupport hfc)
    let k₀ := unitCoarseDilatedHeatProfile (r := R) ht k k.continuous.measurable
      (k.continuous.integrable_of_hasCompactSupport hkc)
    let V := effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) ∘ U.operator
    let Y z := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ a) F G (fun _ ↦ s) (fun _ ↦ s)
      (fun _ ↦ hs.le) (fun _ ↦ hs.le) (ordinaryEffectivePath hm r₀ U.operator start z)
    centeredKernelStatistic μ Y p =
      a*(R⁻¹^2*centeredKernelStatistic μ (physicalRareScreenedTensorPair 0 0 le_rfl le_rfl f₀ k₀ ∘ V) p) := by
  intro s hs T ht F G f₀ k₀ V Y
  have hScale : R^2*T = s := by dsimp only [T]; field_simp [hR.ne']
  have hV : ordinaryEffectivePath hm r₀ U.operator start = V := ordinaryEffectivePath_eq_atRadius hm hr₀ hρ _ _ hAt
  have hEq : Y = physicalMixedHeatTensorFunctional (fun _ : Unit ↦ a) F G (fun _ ↦ s) (fun _ ↦ s)
      (fun _ ↦ hs.le) (fun _ ↦ hs.le) ∘ V := by
    funext w
    dsimp only [Y,Function.comp_apply]
    rw [hV]
  rw [hEq]
  have h := physicalRareScreened_single_start_eq μ hR ht ht a f.continuous k.continuous hfc hkc hFs hKs V p
  dsimp only at h
  rw [physicalMixedTensorUnit_same_at_eq_time (mul_pos (sq_pos_of_pos hR) ht).le hs.le hScale a F G] at h
  exact h

end FixedMass
