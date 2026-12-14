import FixedMass.PhysicalMeanBinaryConvolution
import FixedMass.PhysicalMeanProfileOrder
import FixedMass.OrdinaryCumulantHierarchyPower

/-! The mean generator in the exact relative coordinates used by the
projected covariance and the binary mean convolution. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) meanSpatialFinDecEq : DecidableEq (Fin 1) := Classical.decEq _

def meanUpwardRelativeSource (F : (Fin 3 → UnitTorus) → ℂ) (K : UnitTorus → ℂ)
    (y : Fin 1 → UnitTorus) : ℂ :=
  ∫ z : UnitTorus × UnitTorus, K (z.1-z.2)*F ![z.1,z.2,y 0] ∂(volume : Measure UnitTorus).prod volume

theorem physicalRelativeCumulant_mean_eq_expectedHeatKernel {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (z : Fin 1 → UnitTorus) :
    physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder z =
      ∫ ω,physicalHeatSmoothedKernel ht (V ω) (0,z 0) ∂P := by
  unfold physicalRelativeCumulant physicalHeatCumulant
  rw [uvOrderedCumulant_fin_one]
  rfl

theorem physicalMeanUpwardRelative_eq_endpoint {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator)
    (K : UnitTorus → ℂ) (i : Fin 1) :
    wilsonEndpointRelativeProfile physicalMeanEndpointOrder.symm
      (endpointUpwardSource (physicalUpwardDaughter P ht V i) K) =
      meanUpwardRelativeSource (physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder) K := by
  funext y
  let x := Fin.cons (α := fun _ ↦ UnitTorus) 0 y ∘ physicalMeanEndpointOrder
  have hP (z : UnitTorus × UnitTorus) :
      physicalUpwardDaughter P ht V i (insertUpwardEndpoints x z.1 z.2) =
        physicalRelativeCumulant P ht (fun _ ↦ V) (physicalMeanUpwardOrder i) ![z.1,z.2,y 0] := by
    unfold physicalUpwardDaughter physicalRelativeCumulant physicalMeanUpwardOrder
    congr 1
    funext j
    simp only [Function.comp_apply,Equiv.trans_apply]
    generalize hq : upwardEndpointEquiv i j = k
    rcases k with _ | (_ | ⟨l,b⟩)
    · rfl
    · rfl
    · fin_cases l <;> cases b <;> rfl
  unfold wilsonEndpointRelativeProfile
  rw [Equiv.symm_symm]
  unfold endpointUpwardSource meanUpwardRelativeSource
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change K (z.1-z.2)*physicalUpwardDaughter P ht V i (insertUpwardEndpoints x z.1 z.2) = _
    rw [hP,physicalRelativeCumulant_meanUpwardOrder_eq]

set_option maxHeartbeats 1300000 in
theorem physicalMeanGenerator_relative_eq_upward_add_convolution {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ α M : ℝ} (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2)
    (hM : 0 ≤ M) (s : ℝ) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let H := cutoffHeatLog m hr s
    let K := physicalResidualConnector m α τ
    let M (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂P
    let Y := physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder
    let Z := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder
    (∀ a z, M (a+z.1,a+z.2) = M z) →
    (fun z ↦ ∑ i : Fin 1,physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H i) physicalMeanEndpointOrder z) =
      fun z ↦ meanUpwardRelativeSource Z K z +
        relativeKernelConvolution (relativeKernelConvolution Y (fun z ↦ K (z 0))) Y z := by
  intro τ ht H K M Y Z hMS
  let e (z : UnitTorus × UnitTorus) (j : Fin 1 × Bool) := if j.2 then z.2 else z.1
  have he : Continuous e := by
    apply continuous_pi
    rintro ⟨i,b⟩
    cases b
    · exact continuous_fst
    · exact continuous_snd
  have hMeanC : Continuous M := by
    have h := (continuous_physicalHeatCumulant_of_operator_bound P ht hM
      (fun _ : Fin 1 ↦ V) (fun _ ↦ hV) (fun _ ↦ hB)).comp he
    unfold physicalHeatCumulant at h
    simp only [Function.comp_def,uvOrderedCumulant_fin_one,e,if_true,Bool.false_eq_true,if_false] at h
    exact h
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα' (cutoffTime_pos hr s))))
  have hKE (x : UnitTorus) : K (-x) = K x := congrArg (fun c : ℝ ↦
    ((2*τ*Real.exp (-τ*m) : ℝ) : ℂ)*(c : ℂ))
      (compactTorusHeat4_even 1 (smoothingResidualTime α τ) x)
  have hY : Y = meanRelativeKernel M := funext (physicalRelativeCumulant_mean_eq_expectedHeatKernel P ht V)
  funext y
  rw [Fin.sum_univ_one]
  let i : Fin 1 := 0
  let x := Fin.cons (α := fun _ ↦ UnitTorus) 0 y ∘ physicalMeanEndpointOrder
  have h := physicalGeneratorSlot_eq_upward_add_binary (m := m) P hr hα hα' s hM V hV hB i x
  have hBin (S : (hierarchyRemaining i).powerset) :
      endpointBinarySource (physicalBinaryDaughter (J := {j : Fin 1 // j ∈ S.1}) P ht V false)
        (physicalBinaryDaughter (J := {j : Fin 1 // j ∈ hierarchyRemaining i \ S.1}) P ht V true)
        K (x ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2)) =
      relativeKernelConvolution (relativeKernelConvolution Y (fun z ↦ K (z 0))) Y y := by
    rw [hY]
    exact physicalMeanBinarySource_eq_relativeConvolution P ht V K hK hKE i S y hMeanC hMS
  change physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H i) physicalMeanEndpointOrder y = _
  change physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H i) physicalMeanEndpointOrder y =
    endpointUpwardSource (physicalUpwardDaughter P ht V i) K x + _ at h
  have h' : physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H i) physicalMeanEndpointOrder y =
      endpointUpwardSource (physicalUpwardDaughter P ht V i) K x +
        ∑ S ∈ (hierarchyRemaining i).powerset.attach,
          relativeKernelConvolution (relativeKernelConvolution Y (fun z ↦ K (z 0))) Y y := by
    rw [h]
    congr 1
    exact Finset.sum_congr rfl fun S _ ↦ hBin S
  rw [h']
  rw [Finset.sum_const,Finset.card_attach,Finset.card_powerset,hierarchyRemaining_card]
  norm_num only [Nat.sub_self,pow_zero,one_nsmul]
  apply congrArg (· + relativeKernelConvolution (relativeKernelConvolution Y (fun z ↦ K (z 0))) Y y)
  exact congrFun (physicalMeanUpwardRelative_eq_endpoint P ht V K i) y

end FixedMass
