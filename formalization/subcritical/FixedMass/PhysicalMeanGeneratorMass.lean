import FixedMass.PhysicalMeanUpwardIdentity
import FixedMass.PhysicalBinaryMassByArity
import FixedMass.PhysicalCumulantClock
import FixedMass.OrdinaryCumulantHierarchyPower
import PAM4D.TaggedProjectedIntegrability

/-! The exact scalar ordinary mean source on the physical short clock. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalMeanGenerator_mass_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ α M : ℝ}
    (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2) (hM : 0 ≤ M) (s : ℝ)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (hB : ∀ ω, ‖V ω‖ ≤ M) :
    let r := Real.exp s*r₀
    let ht := mul_pos hα (cutoffTime_pos hr₀ s)
    let H := cutoffHeatLog m hr₀ s
    let a := (r^2 : ℝ) * physicalArityFullMass P ht V 1
    (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
    (r^2 : ℝ) * (∫ x, ∑ i : Fin 1, physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) x) =
      physicalMeanUpwardMass m α r
        (physicalRelativeCumulant P ht (fun _ ↦ V) (physicalMeanUpwardOrder 0)) +
      (2*Real.exp (-(m*r^2)) : ℝ)*a^2 := by
  intro r ht H a hS
  letI : DecidableEq (Fin 1) := fun j k ↦ Classical.propDecidable (j = k)
  let i : Fin 1 := 0
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  let ta := mul_pos hα (sq_pos_of_pos hr)
  have hτ : cutoffTime r₀ s = r^2 := cutoffTime_eq_clockRadius_sq r₀ s
  have he {J : Type} [Fintype J] (Z : J → Ω → UnitTorusOperator) :
      physicalHeatCumulant P ta Z = physicalHeatCumulant P ht Z :=
    physicalHeatCumulant_eq_of_time_eq P ta ht (congrArg (α*·) hτ.symm) Z
  have hTa {J : Type} [Fintype J] (v : UnitTorus) (x : J × Bool → UnitTorus) :
      physicalHeatCumulant P ta (fun _ : J ↦ V) ((v+·) ∘ x) =
        physicalHeatCumulant P ta (fun _ : J ↦ V) x := by rw [he]; exact hS v x
  let J := Fin 1 × Bool
  let K := physicalResidualConnector m α (r^2)
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα' (sq_pos_of_pos hr))))
  let U := endpointUpwardSource (physicalUpwardDaughter P ta V i) K
  let B (S : (hierarchyRemaining i).powerset) (x : J → UnitTorus) :=
    endpointBinarySource (physicalBinaryDaughter (J := {j : Fin 1 // j ∈ S.1}) P ta V false)
      (physicalBinaryDaughter (J := {j : Fin 1 // j ∈ hierarchyRemaining i \ S.1}) P ta V true)
      K (x ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2))
  have hUc : Continuous (physicalUpwardDaughter P ta V i) :=
    (continuous_physicalHeatCumulant_of_operator_bound P ta hM _ (fun _ ↦ hV) (fun _ ↦ hB)).comp
      (continuous_pi fun j ↦ continuous_apply (upwardEndpointEquiv i j))
  have hBc {T : Type} [Fintype T] (o : Bool) : Continuous (physicalBinaryDaughter (J := T) P ta V o) :=
    (continuous_physicalHeatCumulant_of_operator_bound P ta hM _ (fun _ ↦ hV) (fun _ ↦ hB)).comp
      (continuous_pi fun j ↦ continuous_apply (binaryDaughterEndpointEquiv o j))
  have hUi : Integrable U := (endpointUpwardSource_continuous4 _ K hUc hK).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hBi (S : (hierarchyRemaining i).powerset) : Integrable (B S) := by
    have hc : Continuous (B S) := (endpointBinarySource_continuous4 _ _ K (hBc false) (hBc true) hK).comp
      (continuous_pi fun j ↦ continuous_apply (binaryExteriorEquiv i (Finset.mem_powerset.mp S.2) j))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGen (x : J → UnitTorus) : physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) x =
      U x + ∑ S ∈ (hierarchyRemaining i).powerset.attach, B S x := by
    have hh := physicalGeneratorSlot_eq_upward_add_binary (m := m) P hr₀ hα hα' s hM V hV hB i x
    have hU : physicalUpwardDaughter P ta V i = physicalUpwardDaughter P ht V i := by
      funext y
      unfold physicalUpwardDaughter
      rw [he]
    have hD {T : Type} [Fintype T] (o : Bool) :
        physicalBinaryDaughter (J := T) P ta V o = physicalBinaryDaughter P ht V o := by
      funext y
      unfold physicalBinaryDaughter
      rw [he]
    have hK' : physicalResidualConnector m α (cutoffTime r₀ s) = K := congrArg _ hτ
    simpa only [U,B,hK',hU,hD] using hh
  have hUp := physicalUpwardCumulant_oneSlot_mass_eq (m := m) P hα hα' hr hM V hV hB i hTa
  have hUp' : (r^2 : ℝ)*(∫ x,U x) = physicalMeanUpwardMass m α r
      (physicalRelativeCumulant P ht (fun _ ↦ V) (physicalMeanUpwardOrder i)) := by
    change (r^2 : ℝ)*(∫ x,U x) = _ at hUp
    unfold physicalRelativeCumulant at hUp ⊢
    simp_rw [he] at hUp
    exact hUp
  let d : ℂ := (2*r^2*Real.exp (-(m*r^2)) : ℝ)
  let c := physicalArityFullMass P ht V 1
  have hBmass (S : (hierarchyRemaining i).powerset) : (∫ x,B S x) = d*(c*c) := by
    have hc : (hierarchyRemaining i \ S.1).card+S.1.card = 0 :=
      (Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp S.2)).trans (hierarchyRemaining_card i)
    have hc₁ : S.1.card+1 = 1 := by omega
    have hc₂ : (hierarchyRemaining i \ S.1).card+1 = 1 := by omega
    have hMass (k : ℕ) : physicalArityFullMass P ta V k = physicalArityFullMass P ht V k := by
      unfold physicalArityFullMass
      rw [he]
    have hb := physicalGeneratorBinary_mass_eq (m := m) P hα hα' hr hM V hV hB i
      (Finset.mem_powerset.mp S.2) hTa hTa
    change _ = _ at hb
    rw [hc₁,hc₂,hMass] at hb
    exact hb
  have hSumI : Integrable (fun x ↦ ∑ S ∈ (hierarchyRemaining i).powerset.attach, B S x) :=
    integrable_finset_sum _ (fun S _ ↦ hBi S)
  simp_rw [Fin.sum_univ_one]
  change (r^2 : ℝ)*(∫ x,physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) x) = _
  simp_rw [hGen]
  rw [integral_add hUi hSumI,integral_finset_sum _ (fun S _ ↦ hBi S)]
  simp_rw [hBmass]
  rw [Finset.sum_const,Finset.card_attach,Finset.card_powerset,hierarchyRemaining_card]
  norm_num only [Nat.sub_self,pow_zero,one_nsmul]
  rw [mul_add,hUp']
  change _ + ((r^2 : ℝ) : ℂ)*(d*(c*c)) = _ + (2*Real.exp (-(m*r^2)) : ℝ)*
    (((r^2 : ℝ) : ℂ)*c)^2
  simp only [d,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end FixedMass
