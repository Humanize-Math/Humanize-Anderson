import FixedMass.RareWeightedPhysicalProbes
import FixedMass.RarePhysicalOuterTest
import FixedMass.PhysicalNonlinearFrozenMoments

/-! Compact tests are eventually inside the physical chart, and scaled
heat at their observed relative time is the physical cutoff heat. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

def rarePhysicalOuterTestDefault (L : ℝ) [Fact (0 < L)]
    (f : C(Coordinates 4, ℝ)) (hf : HasCompactSupport (f : Coordinates 4 → ℝ)) : C(UnitTorus, ℝ) := by
  classical
  exact if h : tsupport (f : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell L then
    rarePhysicalOuterTest L f.continuous hf h else 0

theorem rarePhysicalOuterTestDefault_eq {L : ℝ} [Fact (0 < L)]
    (f : C(Coordinates 4, ℝ)) (hf : HasCompactSupport (f : Coordinates 4 → ℝ))
    (h : tsupport (f : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell L) :
    rarePhysicalOuterTestDefault L f hf = rarePhysicalOuterTest L f.continuous hf h :=
  by classical simp only [rarePhysicalOuterTestDefault,dif_pos h]

theorem rarePhysicalObservation_relative_heat_eq (d : RareRayleighScales)
    {R α : ℝ} (hR : 0 < R) (n i : ℕ) (hL : d.L n = R⁻¹) :
    R^2*d.linearTime α i n = α*d.τ (rareWeightedProbeIndex i).1 n := by
  rw [RareRayleighScales.linearTime,RareRayleighScales.s,hL]
  field_simp [hR.ne']

theorem rarePhysicalObservation_clock_heat_eq (d : RareRayleighScales)
    {R α r₀ v : ℝ} (hR : 0 < R) (n i : ℕ) (hL : d.L n = R⁻¹)
    (hτ : d.τ (rareWeightedProbeIndex i).1 n = cutoffTime r₀ v) :
    R^2*d.linearTime α i n = α*cutoffTime r₀ v := by
  rw [rarePhysicalObservation_relative_heat_eq d hR n i hL,hτ]

theorem rarePhysical_start_cutoffTime {r₀ : ℝ} :
    cutoffTime r₀ 0 = r₀^2 := by simp [cutoffTime]

end FixedMass
