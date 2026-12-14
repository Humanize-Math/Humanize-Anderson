import FixedMass.RareMarkedFreeRemainder
import FixedMass.RareMarkedMeanLimit
import FixedMass.RareCenteredGraphPairing
import FixedMass.RareRayleighRealParts
import FixedMass.OrdinaryCumulantFlow

/-! The selected centered Gram tests are the real parts of the
physical smoothed marked operator pairings. -/

open Filter Function MeasureTheory PAM4D
open scoped ComplexConjugate ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedGramPhysicalProbeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def markedUnitProbe (d : RareRayleighScales) (n : ℕ) (f : EuclideanRealL2) : UnitTorusL2 :=
  (@rareTorusRescaling (d.L n) (d.hL₀ n)).symm (d.restriction n f)

theorem markedUnitProbe_rescaling (d : RareRayleighScales) (n : ℕ) (f : EuclideanRealL2) :
    @rareTorusRescaling (d.L n) (d.hL₀ n) (d.markedUnitProbe n f) = d.restriction n f :=
  (@rareTorusRescaling (d.L n) (d.hL₀ n)).apply_symm_apply _

theorem markedUnitProbe_conj (d : RareRayleighScales) (n : ℕ) (f : EuclideanRealL2) :
    unitTorusL2Conjugation (d.markedUnitProbe n f) = d.markedUnitProbe n f := by
  letI : Fact (0 < d.L n) := d.hL₀ n
  exact unitConjugation_eq_of_rescaling_complexify (d.L n) (d.markedUnitProbe n f)
    (rareCenteredTorusRestriction (d.L n) f) (d.markedUnitProbe_rescaling n f)

theorem markedUnitProbe_norm_le (d : RareRayleighScales) (n : ℕ) (f : EuclideanRealL2) :
    ‖d.markedUnitProbe n f‖ ≤ ‖f‖ := by
  letI : Fact (0 < d.L n) := d.hL₀ n
  change ‖(rareTorusRescaling (d.L n)).symm (rareCenteredComplexRestriction (d.L n) f)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,← rareCenteredComplexRestrictionCLM_apply]
  exact ((rareCenteredComplexRestrictionCLM (d.L n)).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (rareCenteredComplexRestrictionCLM_norm_le _))

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
theorem centeredRealize_transport_markedUnitProbe_inner (d : RareRayleighScales)
    (n : ℕ) (J : UnitTorusOperator) (f k : EuclideanRealL2) :
    ⟪f,@rareCenteredRealize (d.L n) (d.hL₀ n) (@rareTransportOperator (d.L n) (d.hL₀ n) J) k⟫_ℝ =
      (⟪d.markedUnitProbe n f,J (d.markedUnitProbe n k)⟫_ℂ).re := by
  letI : Fact (0 < d.L n) := d.hL₀ n
  rw [rareCenteredRealize_inner_eq_restriction]
  change (⟪d.restriction n f,rareTransportOperator (d.L n) J (d.restriction n k)⟫_ℂ).re = _
  rw [← d.markedUnitProbe_rescaling n f,← d.markedUnitProbe_rescaling n k,rareTransportOperator_apply,
    (rareTorusRescaling (d.L n)).inner_map_map]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
theorem centeredMarkedSmoothing_eq_physical_probe (d : RareRayleighScales)
    {α : ℝ} (hα : 0 < α) (j n : ℕ) (f : EuclideanRealL2) :
    d.centeredMarkedSmoothing hα j n f =
      @rareCenteredUnitRealification (d.L n) (d.hL₀ n)
        (terminalSmoothing α (d.τ j n) hα.le (d.hτ₀ j n) (d.markedUnitProbe n f)) := by
  letI : Fact (0 < d.L n) := d.hL₀ n
  let S := terminalSmoothing α (d.τ j n) hα.le (d.hτ₀ j n)
  let G := rareTorusRescaling (d.L n)
  let E := centeredTorusL2Embedding (d.L n)
  let Re := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus (d.L n)))
  change rareCenteredSmoothing (d.L n) (α*((d.L n)^2*d.τ j n))
    (mul_nonneg hα.le (d.s_pos j n).le) f =
    E (Re (G (S (d.markedUnitProbe n f))))
  rw [← rareCenteredRealize_transport_terminalSmoothing (d.L n) hα.le (d.hτ₀ j n)]
  change E (Re (rareTransportOperator (d.L n) S
    (rareTorusComplexify (d.L n) (E.toContinuousLinearMap.adjoint f)))) = _
  rw [← rareCenteredTorusRestriction_eq_adjoint,← show G (d.markedUnitProbe n f) =
    rareTorusComplexify (d.L n) (rareCenteredTorusRestriction (d.L n) f) from d.markedUnitProbe_rescaling n f,
    rareTransportOperator_apply]

theorem markedUnitProbe_smoothing_inner (d : RareRayleighScales)
    {α : ℝ} (hα : 0 < α) (j n : ℕ) (f k : EuclideanRealL2) :
    let S := terminalSmoothing α (d.τ j n) hα.le (d.hτ₀ j n)
    ⟪S (d.markedUnitProbe n f),S (d.markedUnitProbe n k)⟫_ℂ =
      (⟪d.centeredMarkedSmoothing hα j n f,d.centeredMarkedSmoothing hα j n k⟫_ℝ : ℂ) := by
  intro S
  letI : Fact (0 < d.L n) := d.hL₀ n
  have h (u : EuclideanRealL2) : unitTorusL2Conjugation (S (d.markedUnitProbe n u)) = S (d.markedUnitProbe n u) := by
    dsimp only [S]
    rw [terminalSmoothing_conjugation_commutes hα (d.hτ₀ j n),d.markedUnitProbe_conj n u]
  apply Complex.ext
  · rw [Complex.ofReal_re,d.centeredMarkedSmoothing_eq_physical_probe hα j n f,
      d.centeredMarkedSmoothing_eq_physical_probe hα j n k]
    exact (rareCenteredUnitRealification_inner_left (d.L n) _ _ (h f)).symm
  · rw [Complex.ofReal_im]
    exact rareRayleigh_inner_im_zero_of_conj (h f) (h k)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
theorem centeredMarkedGram_eq_physical_pair (d : RareRayleighScales)
    {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (U : ℕ → ℕ → UnitTorusOperator)
    (j n : ℕ) (f k : EuclideanRealL2) :
    let S := terminalSmoothing α (d.τ j n) hα.le (d.hτ₀ j n)
    let J := effectiveMarked (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (U j n)
    ⟪f,d.centeredMarkedGram hm hα U (j,n) k⟫_ℝ =
      (kernelPair J (S (d.markedUnitProbe n f)) (S (d.markedUnitProbe n k))).re := by
  intro S J
  dsimp only [centeredMarkedGram,Prod.fst,Prod.snd]
  rw [d.centeredRealize_transport_markedUnitProbe_inner]
  simp only [ContinuousLinearMap.mul_apply,kernelPair]
  exact congrArg Complex.re (terminalSmoothing_inner_symmetric hα.le (d.hτ₀ j n)
    (d.markedUnitProbe n f) (J (S (d.markedUnitProbe n k)))).symm

end RareRayleighScales
end FixedMass
