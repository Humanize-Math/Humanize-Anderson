import FixedMass.PhysicalGeneratorSplit
import FixedMass.PhysicalArityProfile
import PAM4D.WilsonFiniteDuhamelSum

/-! The normalized same-scale hierarchy bound for the generator of each
ordinary frozen-potential cumulant. -/

open Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1600000 in
theorem exists_generatorSlot_normalized_bound {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1/4) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
      [IsProbabilityMeasure P] {m r₀ M : ℝ}, 0 ≤ m → ∀ (hr₀ : 0 < r₀) (s : ℝ),
      Real.exp s * r₀ ≤ 1 → 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator) (i : I),
      (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let r := Real.exp s * r₀
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let k := Fintype.card I
      let q := physicalArityProfile P ht V r p
      (∀ {J : Type} [Fintype J] a x,
        physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
          physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      aritySpatialScale r k * endpointAnchoredNorm r p
          (physicalHeatCumulant P ht (ordinaryGeneratorSlots V (cutoffHeatLog m hr₀ s) i)) ≤
        ENNReal.ofReal C * (q (k+1) +
          ∑ S ∈ (hierarchyRemaining i).powerset, q (S.card+1) * q ((hierarchyRemaining i \ S).card+1)) := by
  obtain ⟨A,hA,hU⟩ := exists_physicalUpwardCumulant_normalized_bound hα hα₁ p
  obtain ⟨B,hB,hT⟩ := exists_physicalBinaryCumulant_normalized_bound hα hα₁ p
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro Ω I _ _ P _ m r₀ M hm hr₀ s hr₁ hM V i hV hVB r ht k q hSta
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  have hτ : cutoffTime r₀ s = r^2 := by
    unfold r cutoffTime
    rw [mul_pow, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat, mul_comm]
  let ha := mul_pos hα (sq_pos_of_pos hr)
  have hTime {J : Type} [Fintype J] (K : J → Ω → UnitTorusOperator) :
      physicalHeatCumulant P ha K = physicalHeatCumulant P ht K :=
    physicalHeatCumulant_eq_of_time_eq P ha ht (congrArg (α*·) hτ.symm) K
  have hSta' {J : Type} [Fintype J] (y : UnitTorus) (x : J × Bool → UnitTorus) :
      physicalHeatCumulant P ha (fun _ : J ↦ V) ((y+·) ∘ x) =
        physicalHeatCumulant P ha (fun _ : J ↦ V) x := by
    rw [hTime]
    exact hSta y x
  let H := physicalResidualConnector m α (cutoffTime r₀ s)
  let U := endpointUpwardSource (physicalUpwardDaughter P ht V i) H
  let T (S : (hierarchyRemaining i).powerset) (x : I × Bool → UnitTorus) :=
    endpointBinarySource (physicalBinaryDaughter (J := {j : I // j ∈ S.1}) P ht V false)
      (physicalBinaryDaughter (J := {j : I // j ∈ hierarchyRemaining i \ S.1}) P ht V true)
      H (x ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2))
  let N (F : (I × Bool → UnitTorus) → ℂ) := aritySpatialScale r k * endpointAnchoredNorm r p F
  have hH : Measurable H := measurable_physicalResidualConnector _ _ _
  have hUm : Measurable U := endpointUpwardSource_measurable _ _
    (physicalUpwardDaughter_measurable P ht V hV i) hH
  have hTm (S : (hierarchyRemaining i).powerset) : Measurable (T S) :=
    (endpointBinarySource_measurable _ _ _ (physicalBinaryDaughter_measurable P ht V hV false)
      (physicalBinaryDaughter_measurable P ht V hV true) hH).comp
      (measurable_pi_lambda _ fun j ↦ measurable_pi_apply (binaryExteriorEquiv i (Finset.mem_powerset.mp S.2) j))
  have hUb : N U ≤ ENNReal.ofReal A * q (k+1) := by
    have hu := hU P hm hr hr₁ V i hV hSta'
    have hCard : Fintype.card (Option (Option {j : I // j ∈ hierarchyRemaining i})) = k+1 := by
      have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      simp only [Fintype.card_option, Fintype.card_coe]
      change (hierarchyRemaining i).card + 1 + 1 = Fintype.card I + 1
      simp only [hierarchyRemaining,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
      omega
    have he := physicalHeatCumulant_normalized_eq_arityProfile P (I := Option (Option
      {j : I // j ∈ hierarchyRemaining i})) ht V hV (fun a x ↦ hSta a x) r p (k+1) hCard
    have hUp : physicalUpwardDaughter P ha V i = physicalUpwardDaughter P ht V i := by
      funext x
      unfold physicalUpwardDaughter
      rw [hTime]
    have hH' : physicalResidualConnector m α (r^2) = H := by
      dsimp only [H]
      rw [hτ]
    rw [hUp,hH',hTime] at hu
    exact hu.trans_eq (congrArg (ENNReal.ofReal A * ·) he)
  have hTb (S : (hierarchyRemaining i).powerset) :
      N (T S) ≤ (ENNReal.ofReal B * q (S.1.card+1)) * q ((hierarchyRemaining i \ S.1).card+1) := by
    have hv := hT P hm hr hr₁ hM V i (Finset.mem_powerset.mp S.2) hV hVB
      hSta' hSta'
    have he₁ := physicalHeatCumulant_normalized_eq_arityProfile P (I := Option {j : I // j ∈ S.1})
      ht V hV (fun a x ↦ hSta a x) r p (S.1.card+1) (by simp)
    have he₂ := physicalHeatCumulant_normalized_eq_arityProfile P
      (I := Option {j : I // j ∈ hierarchyRemaining i \ S.1})
      ht V hV (fun a x ↦ hSta a x) r p ((hierarchyRemaining i \ S.1).card+1)
      (by rw [Fintype.card_option, Fintype.card_coe (hierarchyRemaining i \ S.1)])
    have hBin {J : Type} [Fintype J] (a : Bool) :
        physicalBinaryDaughter (J := J) P ha V a = physicalBinaryDaughter P ht V a := by
      funext x
      unfold physicalBinaryDaughter
      rw [hTime]
    have hH' : physicalResidualConnector m α (r^2) = H := by
      dsimp only [H]
      rw [hτ]
    rw [hBin,hBin,hH',hTime,hTime] at hv
    exact hv.trans_eq (congrArg₂ (fun u v ↦ (ENNReal.ofReal B * u) * v) he₁ he₂)
  have hSum :
      N (fun x ↦ ∑ S ∈ (hierarchyRemaining i).powerset.attach, T S x) ≤
        ∑ S ∈ (hierarchyRemaining i).powerset.attach, N (T S) := by
    simpa only [N,Finset.mul_sum] using mul_le_mul_left'
      (endpointAnchoredNorm_finset_sum_le r p (hierarchyRemaining i).powerset.attach T (fun S _ ↦ hTm S))
        (aritySpatialScale r k)
  change N _ ≤ _
  rw [show physicalHeatCumulant P ht (ordinaryGeneratorSlots V (cutoffHeatLog m hr₀ s) i) =
      fun x ↦ U x + ∑ S ∈ (hierarchyRemaining i).powerset.attach, T S x by
    exact funext (physicalGeneratorSlot_eq_upward_add_binary P hr₀ hα (by linarith) s hM V hV hVB i)]
  refine ((mul_le_mul_left' (endpointAnchoredNorm_add_le r p hUm) (aritySpatialScale r k)).trans_eq
    (mul_add _ _ _)).trans ?_
  have hTb' (S : (hierarchyRemaining i).powerset) :
      N (T S) ≤ ENNReal.ofReal (max A B) *
        (q (S.1.card+1) * q ((hierarchyRemaining i \ S.1).card+1)) := by
    refine (hTb S).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (le_max_right A B)) _
  apply (add_le_add (hUb.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (le_max_left A B)) _))
    (hSum.trans (Finset.sum_le_sum fun S _ ↦ hTb' S))).trans_eq
  rw [mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_attach (hierarchyRemaining i).powerset (fun J : Finset I ↦
    ENNReal.ofReal (max A B) * (q (J.card+1)*q ((hierarchyRemaining i \ J).card+1)))

end FixedMass

