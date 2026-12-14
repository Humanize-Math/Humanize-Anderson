import FixedMass.PhysicalNonlinearCellPairing

/-! Joint measurability of the ordinary nonlinear flow insertion
when the physical cutoff and the test depend on logarithmic time. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem measurable_physicalHeatVector_parameter {Ω : Type*} [MeasurableSpace Ω]
    (t : Ω → ℝ) (x : Ω → UnitTorus) (hT : Measurable t) (hX : Measurable x)
    (ht : ∀ ω, 0 < t ω) :
    Measurable (fun ω ↦ physicalHeatVector (ht ω) (x ω)) := by
  let e := torusOperatorFourierBasis 1
  let v (ω : Ω) : UnitTorusL2 := physicalHeatVector (ht ω) (x ω)
  let K (p : Ω × UnitTorus) := torusHeatKernel 1 (t p.1) (x p.1,p.2)
  have hK : Measurable K := by
    let M (p : Ω × UnitTorus) : ℝ × UnitTorus := (t p.1,x p.1-p.2)
    have hM : Measurable M :=
      (hT.comp measurable_fst).prodMk ((hX.comp measurable_fst).sub measurable_snd)
    change Measurable (fun p ↦ (compactTorusHeat4 1 (M p).1 (M p).2 : ℂ))
    exact (Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_joint_measurable 1)).comp hM
  have hCoeff (k : Grid 4) : Measurable (fun ω ↦ ⟪e k,v ω⟫_ℂ) := by
    let g (p : Ω × UnitTorus) : ℂ := ⟪e k p.2,K p⟫_ℂ
    have hg : Measurable g :=
      (continuous_fst.inner continuous_snd : Continuous
        (fun p : ℂ × ℂ ↦ ⟪p.1,p.2⟫_ℂ)).measurable.comp
        (((Lp.stronglyMeasurable (e k)).measurable.comp measurable_snd).prodMk hK)
    have hInt : Measurable (fun ω ↦ ∫ y, g (ω,y)) :=
      (hg.stronglyMeasurable.integral_prod_right').measurable
    have hEq : (fun ω ↦ ⟪e k,v ω⟫_ℂ) = fun ω ↦ ∫ y, g (ω,y) := by
      funext ω
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [eventuallyEq_physicalHeatVector (ht ω) (x ω)] with y hy
      simp only [g,K,v,hy]
    rwa [hEq]
  let P (s : Finset (Grid 4)) (ω : Ω) : UnitTorusL2 := ∑ k ∈ s, ⟪e k,v ω⟫_ℂ • e k
  have hP (s : Finset (Grid 4)) : Measurable (P s) := by
    let F (c : Grid 4 → ℂ) : UnitTorusL2 := ∑ k ∈ s, c k • e k
    have hF : Continuous F :=
      continuous_finset_sum s (fun k _ ↦ (continuous_apply k).smul continuous_const)
    exact hF.measurable.comp (measurable_pi_lambda _ hCoeff)
  apply measurable_of_tendsto_metrizable' (f := P) atTop hP
  rw [tendsto_pi_nhds]
  intro ω
  simpa only [HasSum,HilbertBasis.repr_apply_apply,P] using e.hasSum_repr (v ω)

set_option maxHeartbeats 850000 in
theorem measurable_physicalHeatSmoothedKernel_parameter {Ω : Type*} [MeasurableSpace Ω]
    (t : Ω → ℝ) (x y : Ω → UnitTorus) (hT : Measurable t) (hx : Measurable x) (hy : Measurable y)
    (ht : ∀ ω, 0 < t ω) (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f)) :
    Measurable (fun p ↦ physicalHeatSmoothedKernel (ht p) (V p) (x p,y p)) := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hL := measurable_physicalHeatVector_parameter t x hT hx ht
  have hR := measurable_physicalHeatVector_parameter t y hT hy ht
  have hW := measurable_operator_apply_random V hV hR
  have hInner : Continuous (fun p : UnitTorusL2 × UnitTorusL2 ↦ ⟪p.1,p.2⟫_ℂ) :=
    continuous_fst.inner continuous_snd
  exact hInner.measurable.comp (hL.prodMk hW)

private theorem measurable_integral_triple_kernel_parameter
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] (μ : Measure X) [SFinite μ]
    (F : (X × X) × Ω → ℝ) (H : (X × X) × Ω → ℝ)
    (hF : Measurable F) (hH : Measurable H) :
    Measurable (fun p : (X × X) × Ω ↦ ∫ v : X × X,
      F ((p.1.1,v.1),p.2)*H (v,p.2)*F ((v.2,p.1.2),p.2) ∂μ.prod μ) := by
  let E := (X × X) × Ω
  let J := E × (X × X)
  let L (p : J) : E := ((p.1.1.1,p.2.1),p.1.2)
  let C (p : J) : E := (p.2,p.1.2)
  let R (p : J) : E := ((p.2.2,p.1.1.2),p.1.2)
  have hL : Measurable L :=
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  have hC : Measurable C := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hR : Measurable R :=
    ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst)
  have h := ((hF.comp hL).mul (hH.comp hC)).mul (hF.comp hR)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ.prod μ)).measurable

private theorem measurable_physicalHeatResidual_profile (m α : ℝ) :
    Measurable (fun p : ℝ × UnitTorus ↦ (2*p.1*Real.exp (-(p.1*m)))*
      compactTorusHeat4 1 ((1-2*α)*p.1) p.2) := by
  let F (p : ℝ × UnitTorus) : ℝ × UnitTorus := ((1-2*α)*p.1,p.2)
  have hF : Measurable F := (measurable_fst.const_mul _).prodMk measurable_snd
  have hHeat : Measurable (fun p : ℝ × UnitTorus ↦ compactTorusHeat4 1 (F p).1 (F p).2) :=
    (compactTorusHeat4_joint_measurable 1).comp hF
  have hE : Measurable (fun p : ℝ × UnitTorus ↦ Real.exp (-(p.1*m))) :=
    Real.continuous_exp.measurable.comp ((measurable_fst.mul_const m).neg)
  have hA : Measurable (fun p : ℝ × UnitTorus ↦ 2*p.1) := measurable_fst.const_mul 2
  exact (hA.mul hE).mul hHeat

set_option maxHeartbeats 850000 in
private theorem measurable_physicalNonlinearInnerHeatKernel_parameter (m α : ℝ) :
    Measurable (fun p : (UnitTorus × UnitTorus) × ℝ ↦ physicalNonlinearInnerHeatKernel m p.2 α p.1.1 p.1.2) := by
  let E := (UnitTorus × UnitTorus) × ℝ
  let A (p : E) : ℝ × UnitTorus := (p.2^2,p.1.1-p.1.2)
  have hA : Measurable A := (measurable_snd.pow_const 2).prodMk
    ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))
  let F (p : ℝ × UnitTorus) : ℝ := (2*p.1*Real.exp (-(p.1*m)))*
    compactTorusHeat4 1 ((1-2*α)*p.1) p.2
  have hF : Measurable F := measurable_physicalHeatResidual_profile m α
  have hEq : (fun p : E ↦ physicalNonlinearInnerHeatKernel m p.2 α p.1.1 p.1.2) = F ∘ A :=
    funext fun p ↦ physicalNonlinearInnerHeatKernel_eq m p.2 α p.1.1 p.1.2
  rw [hEq]
  exact hF.comp hA

set_option maxHeartbeats 1300000 in
theorem measurable_physicalNonlinearFlowKernel_parameter {Ω : Type*} [MeasurableSpace Ω]
    (m α : ℝ) (r t : Ω → ℝ) (hR : Measurable r) (hT : Measurable t) (ht : ∀ ω, 0 < t ω)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f)) :
    Measurable (fun p : (UnitTorus × UnitTorus) × Ω ↦
      physicalNonlinearFlowKernel (ht p.2) m (r p.2) α (V p.2) p.1.1 p.1.2) := by
  let E := (UnitTorus × UnitTorus) × Ω
  let F (p : E) := (physicalHeatSmoothedKernel (ht p.2) (V p.2) p.1).re
  have hx : Measurable (fun p : E ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : E ↦ p.1.2) := measurable_snd.comp measurable_fst
  have hF : Measurable F := Complex.continuous_re.measurable.comp
    (measurable_physicalHeatSmoothedKernel_parameter (t ∘ Prod.snd) _ _ (hT.comp measurable_snd)
      hx hy (fun p ↦ ht p.2) (V ∘ Prod.snd) (fun f ↦ (hV f).comp measurable_snd))
  let H (p : E) := physicalNonlinearInnerHeatKernel m (r p.2) α p.1.1 p.1.2
  have hH : Measurable H := (measurable_physicalNonlinearInnerHeatKernel_parameter m α).comp
    (measurable_fst.prodMk (hR.comp measurable_snd))
  exact measurable_integral_triple_kernel_parameter volume F H hF hH

end FixedMass
