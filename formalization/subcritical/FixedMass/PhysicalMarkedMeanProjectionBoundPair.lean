import FixedMass.PhysicalMarkedMeanForm

/-! The projected marked mean gives a bound for the error in replacing
the expected smoothed response by its scalar zero mode. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ComplexConjugate InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem norm_integral_markedMean_pair_sub_zeroMode_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {r t M : ℝ} (hr : 0 < r) (ht : 0 < t)
    (A : Ω → UnitTorusOperator) (hA : ∀ f, Measurable (fun ω => A ω f))
    (hM : 0 ≤ M) (hB : ∀ ω, ‖A ω‖ ≤ M)
    (u v : UnitTorusL2) :
    let F (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂P
    let e := torusOperatorMode 1 (0:Grid 4)
    let j := ∫ ω,kernelPair (A ω) e e ∂P
    let S := torusFourierHeat t ht.le
    (∀ a z, F (a+z.1,a+z.2) = F z) →
    ‖(∫ ω,kernelPair (A ω) (S v) (S u) ∂P)-j*⟪S v,S u⟫_ℂ‖ ≤
      (∫ y : UnitTorus,uvScaledRelativeWeight r 8 y*
        ‖F (0,y)-j*(compactTorusHeat4 1 (t+t) y:ℝ)‖)*‖v‖*‖u‖ := by
  intro F e j S hSta
  let Z := UnitTorus × UnitTorus
  let ν : Measure Z := (volume : Measure UnitTorus).prod volume
  obtain ⟨C,hC,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hF : Continuous F := by
    have h := continuous_physicalHeatCumulant_of_operator_bound P ht hM (fun _ : Fin 1 => A)
      (fun _ => hA) (fun _ => hB)
    let f (z : Z) (i : Fin 1 × Bool) := if i.2 then z.2 else z.1
    have hf : Continuous f := continuous_pi fun i => by
      rcases i with ⟨_,b⟩
      cases b
      · exact continuous_fst
      · exact continuous_snd
    have hEq : F = (physicalHeatCumulant P ht (fun _ : Fin 1 => A)) ∘ f := by
      funext z
      simp only [F,Function.comp_apply,physicalHeatCumulant,uvOrderedCumulant_fin_one,f,Bool.false_eq_true,if_false,if_true]
    rw [hEq]
    exact h.comp hf
  let T (ω : Ω) : UnitTorusOperator := A ω-j • 1
  let D (z : Z) := F z-j*(compactTorusHeat4 1 (t+t) (z.1-z.2):ℝ)
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hT (f : UnitTorusL2) : Measurable (fun ω => T ω f) := (hA f).sub measurable_const
  have hTb (ω : Ω) : ‖T ω‖ ≤ M+‖j‖*‖(1:UnitTorusOperator)‖ := by
    dsimp only [T]
    exact (norm_sub_le _ _).trans (add_le_add (hB ω) (norm_smul_le j (1:UnitTorusOperator)))
  have hTK (ω : Ω) (z : Z) : ‖physicalHeatSmoothedKernel ht (T ω) z‖ ≤ C*(M+‖j‖*‖(1:UnitTorusOperator)‖) :=
    (hKer _ _).trans (mul_le_mul_of_nonneg_left (hTb ω) hC)
  have hKernel (ω : Ω) (z : Z) : physicalHeatSmoothedKernel ht (T ω) z =
      physicalHeatSmoothedKernel ht (A ω) z-j*(compactTorusHeat4 1 (t+t) (z.1-z.2):ℝ) := by
    dsimp only [T]
    rw [physicalHeatSmoothedKernel_sub_operator ht _ _ z.1 z.2]
    have h : physicalHeatSmoothedKernel ht (j • (1:UnitTorusOperator)) z =
        j*physicalHeatSmoothedKernel ht (1:UnitTorusOperator) z := by
      simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.smul_apply,inner_smul_right]
    rw [h,physicalHeatSmoothedKernel_one_eq]
  have hD (z : Z) : (∫ ω,physicalHeatSmoothedKernel ht (T ω) z ∂P) = D z := by
    have hAz : Measurable (fun ω => physicalHeatSmoothedKernel ht (A ω) z) := by
      change Measurable ((fun p : Z × Ω => physicalHeatSmoothedKernel ht (A p.2) p.1) ∘
        (fun ω : Ω => (z,ω)))
      exact (measurable_physicalHeatKernelField ht A hA).comp (measurable_const.prodMk measurable_id)
    have hAi : Integrable (fun ω => physicalHeatSmoothedKernel ht (A ω) z) P :=
      (integrable_const (C*M)).mono' hAz.aestronglyMeasurable (.of_forall fun ω =>
        (hKer _ _).trans (mul_le_mul_of_nonneg_left (hB ω) hC))
    simp only [hKernel]
    rw [integral_sub hAi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
  have hTform (ω : Ω) : kernelPair (T ω) (S v) (S u) = kernelPair (A ω) (S v) (S u)-j*⟪S v,S u⟫_ℂ := by
    simp only [T,kernelPair,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      inner_sub_right,inner_smul_right]
  have hPairAi : Integrable (fun ω => kernelPair (A ω) (S v) (S u)) P :=
    (integrable_const (‖S v‖*M*‖S u‖)).mono' (measurable_kernelPair hA (S v) (S u)).aestronglyMeasurable
      (.of_forall fun ω => (kernelPair_norm_le (A ω) (S v) (S u)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB ω) (norm_nonneg _)) (norm_nonneg _)))
  have hPair := integral_expectedHeatKernel_pair_eq P ht T hT (.of_forall hTK) u v
  change (∫ z,conj (v z.1)*(∫ ω,physicalHeatSmoothedKernel ht (T ω) z ∂P)*u z.2 ∂ν) =
    ∫ ω,kernelPair (T ω) (S v) (S u) ∂P at hPair
  simp only [hD,hTform] at hPair
  rw [integral_sub hPairAi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at hPair
  rw [← hPair]
  exact norm_markedProjectedMean_pair_le hr ht F hF hSta j u v

end FixedMass
