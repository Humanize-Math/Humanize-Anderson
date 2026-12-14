import FixedMass.PhysicalCumulantSplitFlow
import FixedMass.PhysicalUpwardCumulant
import FixedMass.PhysicalBinaryCumulant
import FixedMass.PhysicalGeneratorSymmetry

/-! Spatial decomposition of the generator of the frozen-potential
ordinary cumulants. Each integral uses the same law at the input scale. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalResidualConnector_continuous (m : ℝ) {α τ : ℝ}
    (hα : α < 1 / 2) (hτ : 0 < τ) :
    Continuous (physicalResidualConnector m α τ) := by
  let c : ℂ := ((2 * τ * Real.exp (-τ * m) : ℝ) : ℂ)
  have hc : Continuous (fun _ : UnitTorus ↦ c) := continuous_const
  have hh : Continuous (fun z : UnitTorus ↦ torusHeatKernel 1 (smoothingResidualTime α τ) (z,0)) :=
    (physicalHeatKernelContinuous (smoothingResidualTime α τ)
      (smoothingResidualTime_pos hα hτ)).continuous.comp (continuous_id.prodMk continuous_const)
  exact (hc.mul hh).congr fun z ↦ by
    simp only [physicalResidualConnector, torusHeatKernel, sub_zero, c]

set_option maxHeartbeats 1300000 in
theorem physicalGeneratorSlot_eq_upward_add_binary {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ α M : ℝ} (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2) (s : ℝ)
    (hM : 0 ≤ M) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hBound : ∀ ω, ‖V ω‖ ≤ M)
    (i : I) (x : I × Bool → UnitTorus) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let H := physicalResidualConnector m α τ
    physicalHeatCumulant P ht (ordinaryGeneratorSlots V (cutoffHeatLog m hr s) i) x =
      endpointUpwardSource (physicalUpwardDaughter P ht V i) H x +
        ∑ S ∈ (hierarchyRemaining i).powerset.attach,
          endpointBinarySource (physicalBinaryDaughter (J := {j : I // j ∈ S.1}) P ht V false)
            (physicalBinaryDaughter (J := {j : I // j ∈ hierarchyRemaining i \ S.1}) P ht V true)
            H (x ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2)) := by
  intro τ ht H
  let Z := UnitTorus × UnitTorus
  let X (j : I) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (x (j,false),x (j,true))
  let Y (ω : Ω) := physicalHeatSmoothedKernel ht
    (V ω * cutoffHeatLog m hr s * V ω) (x (i,false),x (i,true))
  let L (z : Z) (ω : Ω) := H (z.1-z.2)*physicalHeatSmoothedKernel ht (V ω) (x (i,false),z.1)
  let R (z : Z) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (z.2,x (i,true))
  have hK (a b : UnitTorus) :
      Measurable (fun ω ↦ physicalHeatSmoothedKernel ht (V ω) (a,b)) := by
    change Measurable
      ((fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V z.2) z.1) ∘
        (fun ω : Ω ↦ ((a,b),ω)))
    exact (measurable_physicalHeatKernelField ht V hV).comp (measurable_const.prodMk measurable_id)
  obtain ⟨K,hK₀,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  let B := K*M
  have hB₀ : 0 ≤ B := mul_nonneg hK₀ hM
  have hKb (ω : Ω) (z : Z) : ‖physicalHeatSmoothedKernel ht (V ω) z‖ ≤ B :=
    (hKer _ _).trans (mul_le_mul_of_nonneg_left (hBound ω) hK₀)
  have hHc : Continuous H := physicalResidualConnector_continuous m hα' (cutoffTime_pos hr s)
  obtain ⟨A,hA⟩ := (isCompact_range hHc.norm).bddAbove
  have hHb (u : UnitTorus) : ‖H u‖ ≤ A := hA (mem_range_self u)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hHb 0)
  have hLeft : physicalHeatCumulant P ht (ordinaryGeneratorSlots V (cutoffHeatLog m hr s) i) x =
      uvOrderedCumulant P (Function.update X i Y) := by
    unfold physicalHeatCumulant
    congr 1
    funext j ω
    by_cases hj : j = i
    · subst j
      simp only [ordinaryGeneratorSlots, Function.update_self, Y]
    · simp only [ordinaryGeneratorSlots, Function.update_of_ne hj, X]
  rw [hLeft, physicalCumulant_updated_cutoffHeatLog_contract P hr hα hα' s
    (add_nonneg hM hB₀ : 0 ≤ M + B) X i V V (x (i,false)) (x (i,true))
      (fun j ↦ hK _ _) (fun j ω ↦ (hKb ω _).trans (le_add_of_nonneg_left hM))
      hV hV (fun ω ↦ (hBound ω).trans (le_add_of_nonneg_right hB₀))
      (fun ω ↦ (hBound ω).trans (le_add_of_nonneg_right hB₀))]
  change (∫ z : Z, uvOrderedCumulant P (Function.update X i (L z * R z))) = _
  let U (z : Z) := H (z.1-z.2) *
    physicalUpwardDaughter P ht V i (insertUpwardEndpoints x z.1 z.2)
  let T (S : (hierarchyRemaining i).powerset) (z : Z) : ℂ :=
    let x' := x ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2)
    physicalBinaryDaughter P ht V false (unoptionEndpoints (x' ∘ Sum.inl,z.1)) *
      H (z.1-z.2) *
      physicalBinaryDaughter P ht V true (unoptionEndpoints (x' ∘ Sum.inr,z.2))
  have hSplit (z : Z) : uvOrderedCumulant P (Function.update X i (L z * R z)) =
      U z + ∑ S ∈ (hierarchyRemaining i).powerset.attach, T S z := by
    rw [uvOrderedCumulant_update_mul_eq_split P X (L z) (R z) i (fun j ↦ hK _ _)
      (measurable_const.mul (hK _ _)) (hK _ _) (show 0 ≤ B+A*B by positivity)
      (fun j ω ↦ (hKb ω _).trans (le_add_of_nonneg_right (by positivity)))
      (fun ω ↦ by
        dsimp only [L]
        rw [norm_mul]
        exact (mul_le_mul (hHb _) (hKb ω _) (norm_nonneg _) hA₀).trans
          (le_add_of_nonneg_left hB₀))
      (fun ω ↦ (hKb ω _).trans (le_add_of_nonneg_right (by positivity)))]
    unfold orderedCumulantSplitSource
    congr 1
    · dsimp only [U,L,R]
      rw [twoRootOrderedCumulant_mul_left]
      apply congrArg (H (z.1-z.2) * ·)
      unfold physicalUpwardDaughter physicalHeatCumulant twoRootOrderedCumulant
      congr 1
      funext j ω
      rcases j with _ | (_ | j) <;> rfl
    · rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro S _
      let x' := x ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2)
      let l (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (x (i,false),z.1)
      let r (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (z.2,x (i,true))
      have hL : physicalBinaryDaughter P ht V false (unoptionEndpoints (x' ∘ Sum.inl,z.1)) =
          oneRootOrderedCumulant P X l S.1 := by
        unfold physicalBinaryDaughter physicalHeatCumulant oneRootOrderedCumulant
        congr 1
        funext j ω
        cases j <;> rfl
      have hR : physicalBinaryDaughter P ht V true (unoptionEndpoints (x' ∘ Sum.inr,z.2)) =
          oneRootOrderedCumulant P X r (hierarchyRemaining i \ S.1) := by
        unfold physicalBinaryDaughter physicalHeatCumulant oneRootOrderedCumulant
        congr 1
        funext j ω
        cases j <;> rfl
      change oneRootOrderedCumulant P X (fun ω ↦ H (z.1-z.2) * l ω) S.1 *
          oneRootOrderedCumulant P X r (hierarchyRemaining i \ S.1) =
        physicalBinaryDaughter P ht V false (unoptionEndpoints (x' ∘ Sum.inl,z.1)) *
          H (z.1-z.2) * physicalBinaryDaughter P ht V true (unoptionEndpoints (x' ∘ Sum.inr,z.2))
      rw [oneRootOrderedCumulant_mul_left,hL,hR,mul_comm (H (z.1-z.2))]
  have hH : Measurable (fun z : Z ↦ H (z.1-z.2)) :=
    hHc.measurable.comp (measurable_fst.sub measurable_snd)
  have hUi : Integrable U := by
    obtain ⟨hUm,C,hUb⟩ := physicalHeatCumulant_measurable_bounded P ht hM
      (fun _ : Option (Option {j : I // j ∈ hierarchyRemaining i}) ↦ V)
      (fun _ ↦ hV) (fun _ ↦ hBound)
    have hC : 0 ≤ C := (norm_nonneg _).trans (hUb (fun _ ↦ 0))
    apply (integrable_const (A*C)).mono'
    · apply (hH.mul ?_).aestronglyMeasurable
      apply (physicalUpwardDaughter_measurable P ht V hV i).comp
      exact measurable_insertUpwardEndpoints.comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    · exact .of_forall fun z ↦ by
        dsimp only [U,physicalUpwardDaughter]
        rw [norm_mul]
        exact mul_le_mul (hHb _) (hUb _) (norm_nonneg _) hA₀
  have hTi (S : (hierarchyRemaining i).powerset) : Integrable (T S) := by
    obtain ⟨_,C,hCb⟩ := physicalHeatCumulant_measurable_bounded P ht hM
      (fun _ : Option {j : I // j ∈ S.1} ↦ V) (fun _ ↦ hV) (fun _ ↦ hBound)
    obtain ⟨_,D,hDb⟩ := physicalHeatCumulant_measurable_bounded P ht hM
      (fun _ : Option {j : I // j ∈ hierarchyRemaining i \ S.1} ↦ V) (fun _ ↦ hV) (fun _ ↦ hBound)
    have hC : 0 ≤ C := (norm_nonneg _).trans (hCb (fun _ ↦ 0))
    apply (integrable_const (C*A*D)).mono'
    · apply Measurable.aestronglyMeasurable
      dsimp only [T]
      exact (((physicalBinaryDaughter_measurable P ht V hV false).comp
        (measurable_unoptionEndpoints.comp (measurable_const.prodMk measurable_fst))).mul hH).mul
          ((physicalBinaryDaughter_measurable P ht V hV true).comp
            (measurable_unoptionEndpoints.comp (measurable_const.prodMk measurable_snd)))
    · exact .of_forall fun z ↦ by
        dsimp only [T,physicalBinaryDaughter]
        simp only [norm_mul]
        exact mul_le_mul (mul_le_mul (hCb _) (hHb _) (norm_nonneg _) hC) (hDb _)
          (norm_nonneg _) (mul_nonneg hC hA₀)
  simp_rw [hSplit]
  rw [integral_add hUi (integrable_finset_sum _ (fun S _ ↦ hTi S)),
    integral_finset_sum _ (fun S _ ↦ hTi S)]
  rfl

end FixedMass

