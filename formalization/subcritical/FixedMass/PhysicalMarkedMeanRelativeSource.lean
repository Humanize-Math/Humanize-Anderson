import FixedMass.PhysicalMarkedMeanPointSplit

/-! Identification of each marked mean source in the relative
coordinates used by the weighted hierarchy. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def markedMeanRelativeSource (C : (Fin 3 → UnitTorus) → ℂ)
    (A B : UnitTorus × UnitTorus → ℂ) (K : UnitTorus → ℂ) : (Fin 1 → UnitTorus) → ℂ :=
  meanUpwardRelativeSource C K+
    relativeKernelConvolution (relativeKernelConvolution (meanRelativeKernel A) (fun z => K (z 0))) (meanRelativeKernel B)

set_option maxHeartbeats 2300000 in
theorem physicalMarkedMeanAttachment_eq_relativeSource {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (A B : Ω → UnitTorusOperator)
    (hAm : ∀ f, Measurable (fun ω => A ω f)) (hBm : ∀ f, Measurable (fun ω => B ω f))
    (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M)
    (K : UnitTorus → ℂ) (hK : Continuous K) (hKe : ∀ z, K (-z) = K z) (y : Fin 1 → UnitTorus) :
    let MA (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂P
    let MB (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (B ω) z ∂P
    (∀ a z, MB (a+z.1,a+z.2) = MB z) →
    let C := physicalRelativeCumulant P ht (![A,B] : Fin 2 → _) coarseCovarianceOrder
    let L (z : UnitTorus × UnitTorus) (ω : Ω) := K (z.1-z.2)*physicalHeatSmoothedKernel ht (A ω) (0,z.1)
    let R (z : UnitTorus × UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (B ω) (z.2,y 0)
    (∫ z,uvOrderedCumulant P (![L z,R z] : Fin 2 → Ω → ℂ)+(∫ ω,L z ω ∂P)*(∫ ω,R z ω ∂P)) =
      markedMeanRelativeSource C MA MB K y := by
  intro MA MB hBS C L R
  let T := UnitTorus × UnitTorus
  let ν : Measure T := (volume : Measure UnitTorus).prod volume
  have hMC (U : Ω → UnitTorusOperator) (hU : ∀ f, Measurable (fun ω => U ω f)) (hB : ∀ ω, ‖U ω‖ ≤ M) :
      Continuous (fun z : T => ∫ ω,physicalHeatSmoothedKernel ht (U ω) z ∂P) := by
    have h := continuous_physicalHeatCumulant_of_operator_bound P ht hM (fun _ : Fin 1 => U)
      (fun _ => hU) (fun _ => hB)
    let f (z : T) (j : Fin 1 × Bool) := if j.2 then z.2 else z.1
    have hf : Continuous f := continuous_pi fun j => by
      rcases j with ⟨i,b⟩
      cases b
      · exact continuous_fst
      · exact continuous_snd
    have hEq : (fun z : T => ∫ ω,physicalHeatSmoothedKernel ht (U ω) z ∂P) =
        (physicalHeatCumulant P ht (fun _ : Fin 1 => U)) ∘ f := by
      funext z
      simp only [Function.comp_apply,physicalHeatCumulant,uvOrderedCumulant_fin_one,f,Bool.false_eq_true,if_false,if_true]
      rfl
    rw [hEq]
    exact h.comp hf
  have hAC := hMC A hAm hAb
  have hBC := hMC B hBm hBb
  have hCc : Continuous C := by
    have h := continuous_physicalHeatCumulant_of_operator_bound P ht hM (![A,B] : Fin 2 → _)
      (by intro i f; fin_cases i; exact hAm f; exact hBm f)
      (by intro i ω; fin_cases i; exact hAb ω; exact hBb ω)
    exact h.comp (continuous_pi fun j => by
      simp only [Function.comp_apply]
      cases coarseCovarianceOrder j using Fin.cases
      · exact continuous_const
      · exact continuous_apply _)
  have hLeft (z : T) : uvOrderedCumulant P (![L z,R z] : Fin 2 → Ω → ℂ) = K (z.1-z.2)*C ![z.1,z.2,y 0] := by
    let c (i : Fin 2) := (![K (z.1-z.2),1] : Fin 2 → ℂ) i
    let Z (i : Fin 2) := (![fun ω => physicalHeatSmoothedKernel ht (A ω) (0,z.1),R z] : Fin 2 → Ω → ℂ) i
    have hEq : (![L z,R z] : Fin 2 → Ω → ℂ) = fun i ω => c i*Z i ω := by
      funext i ω
      fin_cases i
      · rfl
      · change R z ω = 1*R z ω; rw [one_mul]
    rw [hEq,uvOrderedCumulant_mul_slots,Fin.prod_univ_two]
    change (K (z.1-z.2)*1)*uvOrderedCumulant P Z = _
    rw [mul_one]
    apply congrArg (K (z.1-z.2)*·)
    unfold C physicalRelativeCumulant physicalHeatCumulant
    congr 1
    funext i ω
    fin_cases i <;> rfl
  have hRight (z : T) : (∫ ω,L z ω ∂P)*(∫ ω,R z ω ∂P) = MA (0,z.1)*K (z.1-z.2)*MB (z.2,y 0) := by
    change (∫ ω,K (z.1-z.2)*physicalHeatSmoothedKernel ht (A ω) (0,z.1) ∂P)*MB (z.2,y 0) = _
    rw [integral_const_mul,mul_comm (K (z.1-z.2))]
  let D (z : T) := K (z.1-z.2)*C ![z.1,z.2,y 0]
  let G (z : T) := MA (0,z.1)*K (z.1-z.2)*MB (z.2,y 0)
  have hCoord : Continuous (fun z : T => ![z.1,z.2,y 0]) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hDc : Continuous D := (hK.comp (continuous_fst.sub continuous_snd)).mul (hCc.comp hCoord)
  have hGc : Continuous G := ((hAC.comp (continuous_const.prodMk continuous_fst)).mul
    (hK.comp (continuous_fst.sub continuous_snd))).mul (hBC.comp (continuous_snd.prodMk continuous_const))
  have hDi : Integrable D ν := hDc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGi : Integrable G ν := hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ z,D z+G z ∂ν := integral_congr_ae (.of_forall fun z => by rw [hLeft,hRight])
    _ = _ := by
      rw [integral_add hDi hGi]
      change meanUpwardRelativeSource C K y+(∫ z,MA (0,z.1)*K (z.1-z.2)*MB (z.2,y 0) ∂ν) = _
      rw [stationaryMeanConnector_eq_relativeKernelConvolution MA MB K hAC hBC hK hBS hKe]
      rfl

end FixedMass
