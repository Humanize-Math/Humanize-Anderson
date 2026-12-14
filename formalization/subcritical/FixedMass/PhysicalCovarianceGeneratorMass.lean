import FixedMass.PhysicalGeneratorSplit
import FixedMass.PhysicalUpwardMassIdentity
import FixedMass.PhysicalBinaryMassByArity
import FixedMass.OrdinaryCovarianceSource
import FixedMass.PhysicalUniformCumulantBound
import FixedMass.PhysicalCumulantClock

/-! The exact full mass of the ordinary two-slot generator, with
two upward contractions and four singleton-by-covariance products. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem integrable_endpointUpwardSource_of_bounded {I : Type*} [Fintype I]
    (F : (Option (Option I) → UnitTorus) → ℂ) (H : UnitTorus → ℂ)
    (hF : Continuous F) (hH : Continuous H) : Integrable (endpointUpwardSource F H) := by
  obtain ⟨C,hC⟩ := (isCompact_range hF.norm).bddAbove
  obtain ⟨D,hD⟩ := (isCompact_range hH.norm).bddAbove
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (mem_range_self (fun _ ↦ 0)))
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD (mem_range_self 0))
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  refine (integrable_const (D*C)).mono' (endpointUpwardSource_measurable F H hF.measurable hH.measurable).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  refine (norm_integral_le_of_norm_le (integrable_const (D*C)) (.of_forall fun z ↦ ?_)).trans ?_
  · rw [norm_mul]
    exact mul_le_mul (hD (mem_range_self _)) (hC (mem_range_self _)) (norm_nonneg _) hD₀
  · rw [integral_const,measureReal_univ_eq_one,one_smul]

private theorem integrable_endpointBinarySource_of_bounded {I J : Type*} [Fintype I] [Fintype J]
    (F : (Option I → UnitTorus) → ℂ) (G : (Option J → UnitTorus) → ℂ) (H : UnitTorus → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) : Integrable (endpointBinarySource F G H) := by
  obtain ⟨A,hA⟩ := (isCompact_range hF.norm).bddAbove
  obtain ⟨B,hB⟩ := (isCompact_range hG.norm).bddAbove
  obtain ⟨C,hC⟩ := (isCompact_range hH.norm).bddAbove
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA (mem_range_self (fun _ ↦ 0)))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (mem_range_self 0))
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  refine (integrable_const (A*C*B)).mono'
    (endpointBinarySource_measurable F G H hF.measurable hG.measurable hH.measurable).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  refine (norm_integral_le_of_norm_le (integrable_const (A*C*B)) (.of_forall fun z ↦ ?_)).trans ?_
  · simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (hA (mem_range_self _)) (hC (mem_range_self _)) (norm_nonneg _) hA₀)
      (hB (mem_range_self _)) (norm_nonneg _) (mul_nonneg hA₀ hC₀)
  · rw [integral_const,measureReal_univ_eq_one,one_smul]

set_option maxHeartbeats 2100000 in
theorem physicalCovarianceGenerator_mass_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ α M : ℝ}
    (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2) (hM : 0 ≤ M) (s : ℝ)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M) :
    let r := Real.exp s*r₀
    let ht := mul_pos hα (cutoffTime_pos hr₀ s)
    let H := cutoffHeatLog m hr₀ s
    (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
    (∫ x, ∑ i : Fin 2, physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) x) =
      (∑ i : Fin 2, physicalThirdUpwardMass m α r
        (physicalRelativeCumulant P ht (fun _ ↦ V) (physicalThirdUpwardOrder i))) +
        4 * ((2*r^2*Real.exp (-(m*r^2)) : ℝ) : ℂ) *
          (physicalArityFullMass P ht V 1 * physicalArityFullMass P ht V 2) := by
  intro r ht H hS
  letI : DecidableEq (Fin 2) := fun a b ↦ Classical.propDecidable (a = b)
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  let ta := mul_pos hα (sq_pos_of_pos hr)
  have he {J : Type} [Fintype J] (Z : J → Ω → UnitTorusOperator) :
      physicalHeatCumulant P ta Z = physicalHeatCumulant P ht Z :=
    physicalHeatCumulant_eq_of_time_eq P ta ht (congrArg (α*·) (cutoffTime_eq_clockRadius_sq r₀ s).symm) Z
  have hTa {J : Type} [Fintype J] (a : UnitTorus) (x : J × Bool → UnitTorus) :
      physicalHeatCumulant P ta (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ta (fun _ : J ↦ V) x := by rw [he]; exact hS a x
  let K := physicalResidualConnector m α (r^2)
  have hK : Continuous K := by
    unfold K physicalResidualConnector
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα' (sq_pos_of_pos hr))))
  let B₀ (i : Fin 2) := endpointUpwardSource (physicalUpwardDaughter P ta V i) K
  let B₁ (i : Fin 2) (S : (hierarchyRemaining i).powerset) (x : Fin 2 × Bool → UnitTorus) :=
    endpointBinarySource (physicalBinaryDaughter (J := {j : Fin 2 // j ∈ S.1}) P ta V false)
      (physicalBinaryDaughter (J := {j : Fin 2 // j ∈ hierarchyRemaining i \ S.1}) P ta V true)
      K (fun j ↦ x (binaryExteriorEquiv i (Finset.mem_powerset.mp S.2) j))
  have hBc (i : Fin 2) : Continuous (physicalUpwardDaughter P ta V i) :=
    (continuous_physicalHeatCumulant_of_operator_bound P ta hM _ (fun _ ↦ hV) (fun _ ↦ hB)).comp
      (continuous_pi fun j ↦ continuous_apply (upwardEndpointEquiv i j))
  have hBin {J : Type} [Fintype J] (o : Bool) : Continuous (physicalBinaryDaughter (J := J) P ta V o) :=
    (continuous_physicalHeatCumulant_of_operator_bound P ta hM _ (fun _ ↦ hV) (fun _ ↦ hB)).comp
      (continuous_pi fun j ↦ continuous_apply (binaryDaughterEndpointEquiv o j))
  have hI₀ (i : Fin 2) : Integrable (B₀ i) :=
    integrable_endpointUpwardSource_of_bounded _ K (hBc i) hK
  have hI₁ (i : Fin 2) (S : (hierarchyRemaining i).powerset) : Integrable (B₁ i S) := by
    let e := binaryExteriorEquiv i (Finset.mem_powerset.mp S.2)
    let E := MeasurableEquiv.piCongrLeft (fun _ ↦ UnitTorus) e.symm
    have hE := volume_measurePreserving_piCongrLeft (fun _ ↦ UnitTorus) e.symm
    have hEq (z : Fin 2 × Bool → UnitTorus) : E z = z ∘ e := by
      funext j
      have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ UnitTorus) e.symm z (e j)
      simpa only [e.symm_apply_apply,Function.comp_apply] using hh
    let F := endpointBinarySource
      (physicalBinaryDaughter (J := {j : Fin 2 // j ∈ S.1}) P ta V false)
      (physicalBinaryDaughter (J := {j : Fin 2 // j ∈ hierarchyRemaining i \ S.1}) P ta V true) K
    have hF : Integrable F :=
      integrable_endpointBinarySource_of_bounded _ _ K (hBin false) (hBin true) hK
    have hh := (hE.integrable_comp_emb E.measurableEmbedding).mpr hF
    change Integrable (fun z : Fin 2 × Bool → UnitTorus ↦ F (E z)) at hh
    simp_rw [hEq] at hh
    exact hh
  have hGen (i : Fin 2) :
      physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) =
        fun x ↦ B₀ i x + ∑ S ∈ (hierarchyRemaining i).powerset.attach, B₁ i S x := by
    have hh := funext (physicalGeneratorSlot_eq_upward_add_binary (m := m) P hr₀ hα hα' s hM V hV hB i)
    have hK' : physicalResidualConnector m α (cutoffTime r₀ s) = K := by
      dsimp only [K]
      rw [cutoffTime_eq_clockRadius_sq]
    have hU : physicalUpwardDaughter P ht V i = physicalUpwardDaughter P ta V i := by
      funext x
      unfold physicalUpwardDaughter
      rw [he]
    have hB' {J : Type} [Fintype J] (o : Bool) :
        physicalBinaryDaughter (J := J) P ht V o = physicalBinaryDaughter P ta V o := by
      funext x
      unfold physicalBinaryDaughter
      rw [he]
    simpa only [hK',hU,hB'] using hh
  have hUp (i : Fin 2) : (∫ x,B₀ i x) = physicalThirdUpwardMass m α r
      (physicalRelativeCumulant P ht (fun _ ↦ V) (physicalThirdUpwardOrder i)) := by
    have hh := physicalUpwardCumulant_twoSlot_mass_eq (m := m) P hα hα' hr hM V hV hB i hTa
    have hEq : physicalRelativeCumulant P ta (fun _ ↦ V) (physicalThirdUpwardOrder i) =
        physicalRelativeCumulant P ht (fun _ ↦ V) (physicalThirdUpwardOrder i) :=
      congrArg (fun F ↦ fun x ↦ F (Fin.cons 0 x ∘ physicalThirdUpwardOrder i)) (he _)
    exact hh.trans (congrArg (physicalThirdUpwardMass m α r) hEq)
  let d : ℂ := ((2*r^2*Real.exp (-(m*r^2)) : ℝ) : ℂ)
  let c₁ := physicalArityFullMass P ht V 1
  let b := physicalArityFullMass P ht V 2
  have hM' (k : ℕ) : physicalArityFullMass P ta V k = physicalArityFullMass P ht V k := by
    unfold physicalArityFullMass
    rw [he]
  have hBi (i : Fin 2) (S : (hierarchyRemaining i).powerset) :
      (∫ x,B₁ i S x) = d*(c₁*b) := by
    have hh := physicalGeneratorBinary_mass_eq (m := m) P hα hα' hr hM V hV hB i
      (Finset.mem_powerset.mp S.2) hTa hTa
    change _ = _ at hh
    rw [hM',hM'] at hh
    have hSum : (hierarchyRemaining i \ S.1).card + S.1.card = 1 :=
      (Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp S.2)).trans (hierarchyRemaining_card i)
    have hCases :
        (S.1.card+1 = 1 ∧ (hierarchyRemaining i \ S.1).card+1 = 2) ∨
          (S.1.card+1 = 2 ∧ (hierarchyRemaining i \ S.1).card+1 = 1) := by omega
    rcases hCases with h | h <;> rw [h.1,h.2] at hh
    · exact hh
    · change (∫ x,B₁ i S x) = d*(b*c₁) at hh
      rw [mul_comm b c₁] at hh
      exact hh
  simp_rw [hGen]
  have hInt (i : Fin 2) : Integrable
      (fun x ↦ B₀ i x + ∑ S ∈ (hierarchyRemaining i).powerset.attach, B₁ i S x) :=
    (hI₀ i).add (integrable_finset_sum _ (fun S _ ↦ hI₁ i S))
  rw [integral_finset_sum Finset.univ (fun i _ ↦ hInt i)]
  have hEach (i : Fin 2) :
      (∫ x,B₀ i x + ∑ S ∈ (hierarchyRemaining i).powerset.attach,B₁ i S x) =
        physicalThirdUpwardMass m α r (physicalRelativeCumulant P ht (fun _ ↦ V) (physicalThirdUpwardOrder i)) +
          2*(d*(c₁*b)) := by
    have hInt' : Integrable (fun x ↦ ∑ S ∈ (hierarchyRemaining i).powerset.attach,B₁ i S x) :=
      integrable_finset_sum _ (fun S _ ↦ hI₁ i S)
    rw [integral_add (hI₀ i) hInt',
      integral_finset_sum _ (fun S _ ↦ hI₁ i S),hUp]
    simp_rw [hBi]
    rw [Finset.sum_const,Finset.card_attach,Finset.card_powerset,hierarchyRemaining_card,nsmul_eq_mul]
    norm_num
  simp_rw [hEach]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ + (2 : ℂ)*(2*(d*(c₁*b))) = _ + 4*d*(c₁*b)
  ring

end FixedMass

