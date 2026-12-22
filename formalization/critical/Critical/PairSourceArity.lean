import Critical.PairSourceEndpoint
import FixedMass.PhysicalGeneratorSourceProfile

/-! Scale-normalized cost of each differentiated slot and of the
full relative-coordinate derivative. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceArityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceArityProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000


namespace JoinerCost

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {C r t : ℝ} {H : UnitTorus → ℂ} {H₀ : UnitTorusOperator}

theorem slot (h : JoinerCost H r C) (ht : 0 < t) {M : ℝ} (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (i : I)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hVB : ∀ ω, ‖V ω‖ ≤ M)
    (hJ : ∀ (ω : Ω) (x y : UnitTorus),
      physicalHeatSmoothedKernel ht (V ω * H₀ * V ω) (x,y) = ∫ z : Pair,
        H (z.1-z.2)*physicalHeatSmoothedKernel ht (V ω) (x,z.1)*
          physicalHeatSmoothedKernel ht (V ω) (z.2,y)) :
      let k := Fintype.card I
      let q := physicalArityProfile P ht V r 8
      (∀ {J : Type} [Fintype J] a x,
        physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
          physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      aritySpatialScale r k * endpointAnchoredNorm r 8
          (physicalHeatCumulant P ht (ordinaryGeneratorSlots V H₀ i)) ≤
        ENNReal.ofReal C * (q (k+1) +
          ∑ S ∈ (hierarchyRemaining i).powerset, q (S.card+1) * q ((hierarchyRemaining i \ S).card+1)) := by
  intro k q hSta
  let U := endpointUpwardSource (physicalUpwardDaughter P ht V i) H
  let T (S : (hierarchyRemaining i).powerset) (x : I × Bool → UnitTorus) :=
    endpointBinarySource (physicalBinaryDaughter (J := {j : I // j ∈ S.1}) P ht V false)
      (physicalBinaryDaughter (J := {j : I // j ∈ hierarchyRemaining i \ S.1}) P ht V true)
      H (x ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2))
  let N (F : (I × Bool → UnitTorus) → ℂ) := aritySpatialScale r k * endpointAnchoredNorm r 8 F
  have hH : Measurable H := h.continuous.measurable
  have hUm : Measurable U := endpointUpwardSource_measurable _ _
    (physicalUpwardDaughter_measurable P ht V hV i) hH
  have hTm (S : (hierarchyRemaining i).powerset) : Measurable (T S) :=
    (endpointBinarySource_measurable _ _ _ (physicalBinaryDaughter_measurable P ht V hV false)
      (physicalBinaryDaughter_measurable P ht V hV true) hH).comp
      (measurable_pi_lambda _ fun j ↦ measurable_pi_apply (binaryExteriorEquiv i (Finset.mem_powerset.mp S.2) j))
  have hUb : N U ≤ ENNReal.ofReal C * q (k+1) := by
    have hu := h.up P ht V i hV hSta
    have hCard : Fintype.card (Option (Option {j : I // j ∈ hierarchyRemaining i})) = k+1 := by
      have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      simp only [Fintype.card_option, Fintype.card_coe]
      change (hierarchyRemaining i).card + 1 + 1 = Fintype.card I + 1
      simp only [hierarchyRemaining,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
      omega
    have he := physicalHeatCumulant_normalized_eq_arityProfile P (I := Option (Option
      {j : I // j ∈ hierarchyRemaining i})) ht V hV (fun a x ↦ hSta a x) r 8 (k+1) hCard
    exact hu.trans_eq (congrArg (ENNReal.ofReal C * ·) he)
  have hTb (S : (hierarchyRemaining i).powerset) :
      N (T S) ≤ (ENNReal.ofReal C * q (S.1.card+1)) * q ((hierarchyRemaining i \ S.1).card+1) := by
    have hv := h.binary P ht hM V i (Finset.mem_powerset.mp S.2) hV hVB
      hSta hSta
    have he₁ := physicalHeatCumulant_normalized_eq_arityProfile P (I := Option {j : I // j ∈ S.1})
      ht V hV (fun a x ↦ hSta a x) r 8 (S.1.card+1) (by simp)
    have he₂ := physicalHeatCumulant_normalized_eq_arityProfile P
      (I := Option {j : I // j ∈ hierarchyRemaining i \ S.1})
      ht V hV (fun a x ↦ hSta a x) r 8 ((hierarchyRemaining i \ S.1).card+1)
      (by rw [Fintype.card_option, Fintype.card_coe (hierarchyRemaining i \ S.1)])
    exact hv.trans_eq (congrArg₂ (fun u v ↦ (ENNReal.ofReal C * u) * v) he₁ he₂)
  have hSum :
      N (fun x ↦ ∑ S ∈ (hierarchyRemaining i).powerset.attach, T S x) ≤
        ∑ S ∈ (hierarchyRemaining i).powerset.attach, N (T S) := by
    simpa only [N,Finset.mul_sum] using mul_le_mul_left'
      (endpointAnchoredNorm_finset_sum_le r 8 (hierarchyRemaining i).powerset.attach T (fun S _ ↦ hTm S))
        (aritySpatialScale r k)
  change N _ ≤ _
  rw [show physicalHeatCumulant P ht (ordinaryGeneratorSlots V H₀ i) =
      fun x ↦ U x + ∑ S ∈ (hierarchyRemaining i).powerset.attach, T S x by
    exact funext (generator_split P ht hM V H₀ H h.continuous hJ hV hVB i)]
  refine ((mul_le_mul_left' (endpointAnchoredNorm_add_le r 8 hUm) (aritySpatialScale r k)).trans_eq
    (mul_add _ _ _)).trans ?_
  have hTb' (S : (hierarchyRemaining i).powerset) :
      N (T S) ≤ ENNReal.ofReal (C) *
        (q (S.1.card+1) * q ((hierarchyRemaining i \ S.1).card+1)) := by
    rw [← mul_assoc]
    exact hTb S
  apply (add_le_add (hUb)
    (hSum.trans (Finset.sum_le_sum fun S _ ↦ hTb' S))).trans_eq
  rw [mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_attach (hierarchyRemaining i).powerset (fun J : Finset I ↦
    ENNReal.ofReal (C) * (q (J.card+1)*q ((hierarchyRemaining i \ J).card+1)))


theorem relative (h : JoinerCost H r C) (ht : 0 < t) {M : ℝ} (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M)
    (hJ : ∀ (ω : Ω) (x y : UnitTorus),
      physicalHeatSmoothedKernel ht (V ω * H₀ * V ω) (x,y) = ∫ z : Pair,
        H (z.1-z.2)*physicalHeatSmoothedKernel ht (V ω) (x,z.1)*
          physicalHeatSmoothedKernel ht (V ω) (z.2,y))
    {k : ℕ} (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
      let J (i : Fin k) := ordinaryGeneratorSlots V H₀ i
      let q := physicalArityProfile P ht V r 8
      (∀ {I : Type} [Fintype I] a x, physicalHeatCumulant P ht (fun _ : I ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : I ↦ V) x) →
      (∀ i a x, physicalHeatCumulant P ht (J i) ((a+·) ∘ x) = physicalHeatCumulant P ht (J i) x) →
      ENNReal.ofReal (ordinaryCumulantNorm k r (fun x ↦ ∑ i, physicalRelativeCumulant P ht (J i) e x)) ≤
        ENNReal.ofReal C * ∑ i : Fin k, ordinaryHierarchySlotSource i q := by
  intro J q hS hSJ
  have hr := h.positive
  let G (i : Fin k) := physicalHeatCumulant P ht (J i)
  let F (z : Fin k × Bool → UnitTorus) := ∑ i, G i z
  have hG (i : Fin k) : Measurable (G i) := measurable_physicalHeatCumulant P ht (J i)
    (fun j f ↦ measurable_ordinaryGeneratorSlots_apply V hV H₀ i j f)
  have hF : Measurable F := Finset.measurable_sum _ fun i _ ↦ hG i
  have hFS (a : UnitTorus) (z : Fin k × Bool → UnitTorus) : F (fun j ↦ a+z j) = F z :=
    Finset.sum_congr rfl fun i _ ↦ hSJ i a z
  obtain ⟨hf,B,hb⟩ := physicalGenerator_relative_measurable_bounded P ht hM e V H₀ hV hB
  let w := uvScaledExteriorWeight (n := 2*k-1) (L := 1) r 8
  have hw : Continuous w := uvScaledExteriorWeight_continuous r 8 1
  obtain ⟨D,hD⟩ := (isCompact_range hw).bddAbove
  have hI : Integrable (fun z ↦ w z * ‖F (Fin.cons 0 z ∘ e)‖) := by
    refine (integrable_const (D*B)).mono' (hw.measurable.mul hf.norm).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have hw₀ : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
    rw [Real.norm_of_nonneg (mul_nonneg hw₀ (norm_nonneg _))]
    exact mul_le_mul (hD (mem_range_self z)) (hb z) (norm_nonneg _) (hw₀.trans (hD (mem_range_self z)))
  have hEq := stationaryOrdinaryProfile_anchoredNorm_eq hr k e F hF hFS hI
  change ENNReal.ofReal (ordinaryCumulantNorm k r (fun z ↦ F (Fin.cons 0 z ∘ e))) ≤ _
  rw [← hEq]
  refine (mul_le_mul_left' (endpointAnchoredNorm_finset_sum_le r 8 Finset.univ G (fun i _ ↦ hG i))
    (aritySpatialScale r k)).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := h.slot P ht hM V i hV hB hJ hS
  change aritySpatialScale r (Fintype.card (Fin k))*endpointAnchoredNorm r 8 (G i) ≤
    ENNReal.ofReal C * ordinaryHierarchySlotSource i q at hh
  simpa only [Fintype.card_fin] using hh


end JoinerCost

end Critical.Shield.Alarm.Mass.Force.Mean
