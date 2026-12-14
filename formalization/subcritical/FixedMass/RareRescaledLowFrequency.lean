import FixedMass.RarePhysicalHeatBand
import FixedMass.RareRayleighRescaledSquare

/-! The exact low-frequency equation in the rescaled coordinates uses
the same physical smoothed potential as the selected limiting kernel. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareRescaledLowFrequencyUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def rareScaledSmoothedPotential (L m α τ : ℝ) [Fact (0 < L)]
    (hm : 0 < m) (hα : 0 ≤ α) (hτ : 0 < τ) (U : UnitTorusOperator) : PhysicalTorusOperator L :=
  let S := terminalSmoothing α τ hα hτ
  let V := effectivePotential (cutoffGreen m τ hm hτ) U
  ((L^2 : ℝ)⁻¹ : ℂ) • rareTransportOperator L (S*V*S)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem rareRescaled_low_smoothed_identity_of_later_solution (L : ℝ) [Fact (0 < L)]
    {m α τ b : ℝ} (hm : 0 < m) (hα₀ : 0 ≤ α) (hα : α < 1) (hτ : 0 < τ) (hb : 0 < b)
    (U B : UnitTorusOperator) (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (u : UnitTorusDomain) (f : UnitTorusL2) (hEq : screenedOperator m b hm hb (U-B) u = f) :
    let hL := (Fact.out : 0 < L)
    let s := L^2*τ
    let hs := mul_pos (sq_pos_of_pos hL) hτ
    let m₀ := m/L^2
    let hm₀ := div_pos hm (sq_pos_of_pos hL)
    let y := rareTorusRescaling L (u : UnitTorusL2)
    let F := ((L^2 : ℝ)⁻¹ : ℂ) • rareTorusRescaling L (f-freeCorrection m b hm hb u-B u)
    let H := rareTorusCompensatedHeat (L := L) α m₀ s hα hs
    let S := rareTransportOperator L (terminalSmoothing α τ hα₀ hτ)
    rareTorusHeatBand L m₀ α s hα₀ hs.le y =
      rareTorusCutoffGreen L m₀ s hm₀ hs (rareScaledSmoothedPotential L m α τ hm hα₀ hτ U (H y)) +
        S (rareScaledScreenedInverse L m τ hm hτ U F) := by
  intro hL s hs m₀ hm₀ y F H S
  let J := rareTorusRescaling L
  let S₀ := terminalSmoothing α τ hα₀ hτ
  let K := cutoffGreen m τ hm hτ
  let V := effectivePotential K U
  let R := screenedInverse m τ hm hτ U
  let H₀ := rareCompensatedHeat α m τ hα hτ
  let F₀ := f-freeCorrection m b hm hb u-B u
  let A := rareTransportOperator L (S₀*V*S₀)
  let c : ℂ := (L^2:ℝ)
  let K' := rareTransportOperator L K
  let R' := rareTransportOperator L R
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hL).ne'
  have h := screened_low_smoothed_identity_of_later_solution hm hα₀ hα hτ hb U B hInv u f hEq
  have hRaw : J ((S₀*(1-massiveHeat m τ hτ)) (u : UnitTorusL2)) =
      J (K ((S₀*V*S₀) (H₀ u))) + J (S₀ (R F₀)) := by
    have hh := congrArg J h
    simpa only [map_add,map_sub,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply,K,S₀,V,H₀,R,F₀] using hh
  have hHeat : J ((S₀*(1-massiveHeat m τ hτ)) u) = rareTorusHeatBand L m₀ α s hα₀ hs.le y := by
    rw [← rareTransportOperator_apply,rareTorusHeatBand_rescale L hα₀ hτ]
  have hK : rareTorusCutoffGreen L m₀ s hm₀ hs = c • K' := by
    ext f : 1
    obtain ⟨g,rfl⟩ := J.surjective f
    rw [ContinuousLinearMap.smul_apply]
    change rareTorusCutoffGreen L m₀ s hm₀ hs (J g) = c • rareTransportOperator L K (J g)
    rw [rareTransportOperator_apply]
    exact rareTorusCutoffGreen_rescale L hm hτ g
  have hH : J (H₀ u) = H y := by rw [← rareTransportOperator_apply,rareTorusCompensatedHeat_rescale L hα hτ]
  have hLhs : J (K ((S₀*V*S₀) (H₀ u))) = K' (A (H y)) := by
    rw [← rareTransportOperator_apply,← rareTransportOperator_apply,hH]
  have hRhs : J (S₀ (R F₀)) = S (R' (J F₀)) := by
    rw [← rareTransportOperator_apply,← rareTransportOperator_apply]
  rw [hHeat,hLhs,hRhs] at hRaw
  have hV' : rareScaledSmoothedPotential L m α τ hm hα₀ hτ U = c⁻¹ • A := by
    dsimp only [rareScaledSmoothedPotential,c,A]
  have hRes : rareScaledScreenedInverse L m τ hm hτ U = c • R' := rfl
  change _ = _ + S (rareScaledScreenedInverse L m τ hm hτ U (c⁻¹ • J F₀))
  have hLeft : rareTorusCutoffGreen L m₀ s hm₀ hs
      (rareScaledSmoothedPotential L m α τ hm hα₀ hτ U (H y)) = K' (A (H y)) := by
    rw [hK,hV']
    simp only [ContinuousLinearMap.smul_apply,map_smul,smul_smul,inv_mul_cancel₀ hc,one_smul]
  have hRight : rareScaledScreenedInverse L m τ hm hτ U (c⁻¹ • J F₀) = R' (J F₀) := by
    rw [hRes]
    simp only [ContinuousLinearMap.smul_apply,map_smul,smul_smul,inv_mul_cancel₀ hc,one_smul]
  rwa [hLeft,hRight]

end FixedMass
