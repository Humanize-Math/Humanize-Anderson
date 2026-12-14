import FixedMass.PhysicalMeanGeneratorSpatial
import FixedMass.PhysicalProjectedMeanUpward
import FixedMass.ProjectedCumulantJumpDecay
import PAM4D.TaggedProjectedIntegrability

/-! The projected covariance contribution to the mean equation
at a larger observation radius. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem continuous_meanUpwardRelativeSource (F : (Fin 3 → UnitTorus) → ℂ) (K : UnitTorus → ℂ)
    (hF : Continuous F) (hK : Continuous K) : Continuous (meanUpwardRelativeSource F K) := by
  let Z := Fin 1 → UnitTorus
  let X := UnitTorus × UnitTorus
  have hArg : Continuous (fun p : Z × X ↦ ![p.2.1,p.2.2,p.1 0]) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
    · exact (continuous_apply 0).comp continuous_fst
  have h := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure UnitTorus).prod volume)
    (f := fun z : Z ↦ fun x : X ↦ K (x.1-x.2)*F ![x.1,x.2,z 0])
    ((hK.comp ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))).mul
      (hF.comp hArg)) isCompact_univ
  simpa only [Measure.restrict_univ,meanUpwardRelativeSource] using h

theorem meanUpwardRelativeSource_even (F : (Fin 3 → UnitTorus) → ℂ) (K : UnitTorus → ℂ)
    (hF : ∀ z, F (-z) = F z) (hK : ∀ z, K (-z) = K z) (y : Fin 1 → UnitTorus) :
    meanUpwardRelativeSource F K (-y) = meanUpwardRelativeSource F K y := by
  let T := UnitTorus
  let X := T × T
  let e := (MeasurableEquiv.neg T).prodCongr (MeasurableEquiv.neg T)
  let μ : Measure X := (volume : Measure T).prod volume
  have he : MeasurePreserving e μ μ := measurePreserving_unitTorus_neg.prod measurePreserving_unitTorus_neg
  have h := he.integral_comp' (fun z : X ↦ K (z.1-z.2)*F ![z.1,z.2,(-y) 0])
  unfold meanUpwardRelativeSource
  rw [← h]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change K ((-z.1)-(-z.2))*F ![-z.1,-z.2,-y 0] = K (z.1-z.2)*F ![z.1,z.2,y 0]
  rw [show -z.1-(-z.2) = -(z.1-z.2) by abel,hK]
  have he' : ![-z.1,-z.2,-y 0] = -(![z.1,z.2,y 0] : Fin 3 → T) := by
    funext j
    fin_cases j <;> rfl
  rw [he',hF]

set_option maxHeartbeats 1300000 in
theorem exists_physicalMeanUpwardRelative_projected_transport_le {α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {m r R M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r < R → r ≤ 1 → 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let t := α*r^2
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := physicalResidualConnector m α (r^2)
      let Z := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      (∀ z, Z (-z) = Z z) →
      ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*R^2)
        (compactRelativeSmoothing4 1 (α*(R^2-r^2)) (meanUpwardRelativeSource Z K))) ≤
      C*ordinaryCumulantNorm 2 r (removeCumulantDiagonal t Z) := by
  obtain ⟨A,hA,hUp⟩ := exists_physicalProjectedMeanUpward_le hα hα'
  obtain ⟨B,hB,hTrans⟩ := projectedCumulant_scaleTransport_of_exact hα 1
  refine ⟨B*A,mul_nonneg hB hA,?_⟩
  intro Ω _ P _ m r R M hm hr hrR hr₁ hM V hV hVB t ht K Z hS hZE
  let F' := physicalUpwardDaughter P ht V (0 : Fin 1)
  let e := physicalMeanEndpointOrder.symm
  let e' := taggedMeanUpwardOrder4
  let F := meanUpwardRelativeSource Z K
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos (by linarith) (sq_pos_of_pos hr))))
  have hKE (x : UnitTorus) : K (-x) = K x := congrArg (fun c : ℝ ↦
    ((2*r^2*Real.exp (-(r^2)*m) : ℝ) : ℂ)*(c : ℂ))
      (compactTorusHeat4_even 1 (smoothingResidualTime α (r^2)) x)
  have hF' : Continuous F' :=
    (continuous_physicalHeatCumulant_of_operator_bound P ht hM _ (fun _ ↦ hV) (fun _ ↦ hVB)).comp
      (continuous_pi fun j ↦ continuous_apply (upwardEndpointEquiv (0 : Fin 1) j))
  have hF'S (a : UnitTorus) (z : Option (Option (Fin 1 × Bool)) → UnitTorus) :
      F' ((a+·) ∘ z) = F' z := hS a (z ∘ upwardEndpointEquiv (0 : Fin 1))
  have he₀ : wilsonEndpointRelativeProfile e (endpointUpwardSource F' K) = F :=
    physicalMeanUpwardRelative_eq_endpoint P ht V K 0
  have he₁ : wilsonEndpointRelativeProfile e' F' = Z := by
    change (fun z ↦ physicalHeatCumulant P ht (fun _ ↦ V)
      ((Fin.cons (α := fun _ ↦ UnitTorus) 0 z ∘ taggedMeanUpwardOrder4.symm) ∘
        upwardEndpointEquiv (0 : Fin 1))) = _
    exact physicalRelativeCumulant_meanUpwardOrder_eq P ht V (0 : Fin 1)
  have hF : Continuous F := by
    rw [← he₀]
    exact wilsonEndpointRelativeProfile_continuous e (endpointUpwardSource_continuous4 F' K hF' hK)
  obtain ⟨S,hS'⟩ := (isCompact_range hF.norm).bddAbove
  have hProj := hUp hm hr hr₁ e e' F' hF' hF'S
  rw [he₀,he₁] at hProj
  let p := 4-2*(1:ℤ)
  have hRatio : (r/R)^2*(R/r)^p = 1 := by
    dsimp only [p]
    norm_num only [show (4-2*(1:ℤ)) = 2 by decide,zpow_ofNat]
    field_simp [hr.ne',(hr.trans hrR).ne']
  have hT := hTrans hr hrR p F (compactRelativeSmoothing4 1 (α*(R^2-r^2)) F)
    hF.measurable (fun z ↦ hS' (mem_range_self z)) (meanUpwardRelativeSource_even Z K hZE hKE) rfl
  rw [mul_assoc B,hRatio,mul_one] at hT
  exact hT.trans ((mul_le_mul_of_nonneg_left hProj hB).trans_eq (mul_assoc _ _ _).symm)

end FixedMass
