import FixedMass.RareCenteredLowFrequency
import FixedMass.PhysicalEffectiveKernelReal
import FixedMass.ScreeningPhysicalScaleGap

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareCenteredLowGapUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem rareCentered_low_smoothed_identity_of_physical_gap (L : ℝ) [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {m δ α ρ b : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : α < 1) (hρ : 0 < ρ) (hb : 0 < b)
    (U : ScreeningPotentialSection Ω) (ω : Ω) (V : UnitTorusOperator)
    (p : UnitTorusDomain) (f : UnitTorusL2) (hp : unitTorusL2Conjugation (p : UnitTorusL2) = p)
    (hGap : physicalScreeningGapAt m hm hρ δ (U.operator ω))
    (hEq : screenedOperator m b hm hb (U.operator ω-V) p = f) :
    let τ := ρ^2
    let hτ := pow_pos hρ 2
    let hL := (Fact.out : 0 < L)
    let s := L^2*τ
    let hs := mul_pos (sq_pos_of_pos hL) hτ
    let m₀ := m/L^2
    let hm₀ := div_pos hm (sq_pos_of_pos hL)
    let y := rareCenteredUnitRealification L (p : UnitTorusL2)
    let H := rareCenteredRealize (rareTorusCompensatedHeat (L := L) α m₀ s hα' hs)
    let A := rareCenteredRealize (rareScaledSmoothedPotential L m α τ hm hα.le hτ (U.operator ω))
    let R := rareCenteredUnitRealification L ((terminalSmoothing α τ hα.le hτ *
      screenedInverse m τ hm hτ (U.operator ω)) (f-freeCorrection m b hm hb p-V p))
    rareCenteredRealize (rareTorusHeatBand L m₀ α s hα.le hs.le) y =
      rareCenteredRealize (rareTorusCutoffGreen L m₀ s hm₀ hs) (A (H y)) + R := by
  intro τ hτ hL s hs m₀ hm₀ y H A R
  let W := U.operator ω
  have hInv : IsUnit (1-W*cutoffGreen m τ hm hτ) :=
    screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ) W (U.operator_inner_symmetric ω) hGap
  have h := @rareCentered_low_smoothed_identity_of_later_solution L _ m α τ b
    hm hα hα' hτ hb (U.operator ω) V hInv (U.operator_conjugation_commutes ω) p f hp hEq
  with_reducible exact h

end FixedMass
