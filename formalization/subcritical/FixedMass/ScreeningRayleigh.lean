import FixedMass.ScreeningForm
import FixedMass.ScreeningMultiplication
import FixedMass.PhysicalInverseLocalCutoff

/-! Dirichlet form tests at a screening centre, realized by zero-extended
smooth tests and closure in the (H^1) graph norm. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev UnitTorusH1Ambient := UnitTorusL2 × (Fin 4 → UnitTorusL2)

def unitTorusWeakGradientGraph : Set UnitTorusH1Ambient :=
  {p | ∀ (j : Fin 4) (k : Grid 4), unitTorusFourier (p.2 j) k =
    (Complex.I * (periodicFrequency 1 k j : ℂ)) * unitTorusFourier p.1 k}

private theorem continuous_unitTorusFourier (k : Grid 4) :
    Continuous (fun u : UnitTorusL2 ↦ unitTorusFourier u k) := by
  change Continuous (fun u : UnitTorusL2 ↦ (torusOperatorFourierBasis 1).repr u k)
  simp_rw [HilbertBasis.repr_apply_apply]
  exact (innerSL ℂ (torusOperatorFourierBasis 1 k)).continuous

theorem isClosed_unitTorusWeakGradientGraph : IsClosed unitTorusWeakGradientGraph := by
  rw [show unitTorusWeakGradientGraph = ⋂ (j : Fin 4) (k : Grid 4),
    {p : UnitTorusH1Ambient | unitTorusFourier (p.2 j) k =
      (Complex.I * (periodicFrequency 1 k j : ℂ)) * unitTorusFourier p.1 k} by
    ext p
    simp [unitTorusWeakGradientGraph]]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ isClosed_eq ?_ ?_
  · exact (continuous_unitTorusFourier k).comp ((continuous_apply j).comp continuous_snd)
  · exact continuous_const.mul ((continuous_unitTorusFourier k).comp continuous_fst)

def unitTorusSmoothGraph (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x ↦ F (torusProjection4 1 x))) : UnitTorusH1Ambient :=
  (torusInitialDataL2 F, fun j ↦ unitCutoffJetL2 F hF j 1)

theorem unitTorusSmoothGraph_mem (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x ↦ F (torusProjection4 1 x))) :
    unitTorusSmoothGraph F hF ∈ unitTorusWeakGradientGraph := by
  intro j k
  simpa only [unitTorusSmoothGraph, unitTorusFourier, pow_one] using unitCutoffJetL2_repr F hF j 1 k

def unitTorusH10 (G : Set UnitTorus) : Set UnitTorusH1Ambient :=
  closure {p | ∃ (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x ↦ F (torusProjection4 1 x))),
    tsupport (F : UnitTorus → ℂ) ⊆ G ∧ p = unitTorusSmoothGraph F hF}

theorem unitTorusH10_subset_graph (G : Set UnitTorus) :
    unitTorusH10 G ⊆ unitTorusWeakGradientGraph :=
  closure_minimal (by rintro _ ⟨F, hF, _, rfl⟩; exact unitTorusSmoothGraph_mem F hF)
    isClosed_unitTorusWeakGradientGraph

def graphFreeEnergy (m : ℝ) (p : UnitTorusH1Ambient) : ℝ :=
  m * ‖p.1‖ ^ 2 + ∑ j : Fin 4, ‖p.2 j‖ ^ 2

private theorem hasSum_sq_fourier (u : UnitTorusL2) :
    HasSum (fun k : Grid 4 ↦ ‖unitTorusFourier u k‖ ^ 2) (‖u‖ ^ 2) := by
  let e := (torusOperatorFourierBasis 1).repr
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (e u)
  change HasSum (fun k ↦ ‖e u k‖ ^ (2 : ℝ≥0∞).toReal) (‖e u‖ ^ (2 : ℝ≥0∞).toReal) at h
  rw [ENNReal.toReal_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at h
  simpa only [e.norm_map, Real.rpow_natCast] using h

private theorem hasSum_graph_term (p : UnitTorusH1Ambient)
    (hp : p ∈ unitTorusWeakGradientGraph) (j : Fin 4) :
    HasSum (fun k : Grid 4 ↦ (periodicFrequency 1 k j) ^ 2 * ‖unitTorusFourier p.1 k‖ ^ 2)
      (‖p.2 j‖ ^ 2) := by
  convert hasSum_sq_fourier (p.2 j) using 1
  funext k
  rw [hp j k, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    mul_pow, Real.norm_eq_abs, sq_abs]

theorem hasSum_massiveFrequency_of_graph (m : ℝ) {p : UnitTorusH1Ambient}
    (hp : p ∈ unitTorusWeakGradientGraph) :
    HasSum (fun k : Grid 4 ↦ massiveFrequency m k * ‖unitTorusFourier p.1 k‖ ^ 2)
      (graphFreeEnergy m p) := by
  have h := ((hasSum_sq_fourier p.1).mul_left m).add
    (hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) ↦ hasSum_graph_term p hp j)
  convert h using 1
  funext k
  simp [massiveFrequency, squareSum, add_mul, Finset.sum_mul]

theorem graphFreeEnergy_eq_fourier (m : ℝ) {p : UnitTorusH1Ambient}
    (hp : p ∈ unitTorusWeakGradientGraph) :
    graphFreeEnergy m p = unitTorusFreeFormEnergy m p.1 :=
  (hasSum_massiveFrequency_of_graph m hp).tsum_eq.symm

def graphScreenedEnergy (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (p : UnitTorusH1Ambient) : ℝ :=
  graphFreeEnergy m p + (⟪p.1, (freeCorrection m τ hm hτ - U) p.1⟫_ℂ).re

theorem graphScreenedEnergy_eq_form (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) {p : UnitTorusH1Ambient} (hp : p ∈ unitTorusWeakGradientGraph) :
    graphScreenedEnergy m τ hm hτ U p = screenedFormEnergy m τ hm hτ U p.1 := by
  rw [graphScreenedEnergy, screenedFormEnergy, graphFreeEnergy_eq_fourier m hp]

theorem continuous_graphScreenedEnergy (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) : Continuous (graphScreenedEnergy m τ hm hτ U) := by
  unfold graphScreenedEnergy graphFreeEnergy
  exact ((continuous_const.mul (continuous_fst.norm.pow 2)).add
    (continuous_finset_sum _ (fun j _ ↦ (((continuous_apply j).comp continuous_snd).norm.pow 2)))).add
    (Complex.continuous_re.comp (continuous_fst.inner
      ((freeCorrection m τ hm hτ - U).continuous.comp continuous_fst)))

def unitTorusRayleighTest (G : Set UnitTorus) :=
  {p : UnitTorusH1Ambient | p ∈ unitTorusH10 G ∧ ‖p.1‖ = 1}

def unitTorusLocalEnergy (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (G : Set UnitTorus) : ℝ :=
  ⨅ p : unitTorusRayleighTest G, τ * graphScreenedEnergy m τ hm hτ U p.1

theorem separableSpace_unitTorusL2 : SeparableSpace UnitTorusL2 := by
  let e := torusOperatorFourierBasis 1
  let F (s : Finset (Grid 4)) (a : (k : s) → ℂ) : UnitTorusL2 := ∑ k, a k • e k
  let S := ⋃ s : Finset (Grid 4), range (F s)
  have hSep : IsSeparable S := IsSeparable.iUnion fun s ↦ isSeparable_range <|
    continuous_finset_sum _ (fun k _ ↦ (continuous_apply k).smul continuous_const)
  have hDense : Dense S := by
    intro u
    apply isClosed_closure.mem_of_tendsto (e.hasSum_repr u)
    apply Eventually.of_forall
    intro s
    apply subset_closure
    refine mem_iUnion.mpr ⟨s, ⟨fun k ↦ e.repr u k, ?_⟩⟩
    exact Finset.sum_coe_sort s (fun k ↦ e.repr u k • e k)
  exact hDense.isSeparable_iff.mp hSep

private theorem lowerBound_graphScreenedEnergy {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) {G : Set UnitTorus} (p : unitTorusRayleighTest G) :
    -(τ * ‖freeCorrection m τ hm hτ - U‖) ≤ τ * graphScreenedEnergy m τ hm hτ U p.1 := by
  let V := freeCorrection m τ hm hτ - U
  have hu : ‖p.1.1‖ = 1 := p.2.2
  have hI : |(⟪p.1.1, V p.1.1⟫_ℂ).re| ≤ ‖V‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    simp only [hu, one_mul]
    simpa only [hu, mul_one] using V.le_opNorm p.1.1
  have hFree : 0 ≤ graphFreeEnergy m p.1 := by
    unfold graphFreeEnergy
    exact add_nonneg (mul_nonneg hm.le (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ hτ.le
  change -‖V‖ ≤ graphFreeEnergy m p.1 + (⟪p.1.1, V p.1.1⟫_ℂ).re
  exact (abs_le.mp hI).1.trans (le_add_of_nonneg_left hFree)

theorem exists_rayleigh_denseSeq {G : Set UnitTorus} [Nonempty (unitTorusRayleighTest G)] :
    ∃ q : ℕ → unitTorusRayleighTest G, DenseRange q := by
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  exact exists_dense_seq _

theorem unitTorusLocalEnergy_eq_iInf_dense {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) {G : Set UnitTorus}
    (q : ℕ → unitTorusRayleighTest G) (hq : DenseRange q) :
    unitTorusLocalEnergy m τ hm hτ U G =
      ⨅ n, τ * graphScreenedEnergy m τ hm hτ U (q n).1 := by
  let f (p : unitTorusRayleighTest G) := τ * graphScreenedEnergy m τ hm hτ U p.1
  have hf : Continuous f := continuous_const.mul
    ((continuous_graphScreenedEnergy m τ hm hτ U).comp continuous_subtype_val)
  have hb : BddBelow (range f) := ⟨_, forall_mem_range.mpr (lowerBound_graphScreenedEnergy hm hτ U)⟩
  have hbq : BddBelow (range (f ∘ q)) := hb.mono (range_comp_subset_range _ _)
  haveI : Nonempty (unitTorusRayleighTest G) := ⟨q 0⟩
  change (⨅ p, f p) = ⨅ n, f (q n)
  apply le_antisymm
  · exact le_ciInf fun n ↦ ciInf_le hb (q n)
  · apply le_ciInf
    intro p
    exact hq.induction_on p (isClosed_Ici.preimage hf) (fun n ↦ ciInf_le hbq n)

theorem measurable_unitTorusLocalEnergy {Ω : Type*} [MeasurableSpace Ω]
    {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (U : Ω → UnitTorusOperator) (G : Set UnitTorus)
    (hApply : ∀ u, Measurable (fun sample ↦ U sample u)) :
    Measurable (fun sample ↦ unitTorusLocalEnergy m τ hm hτ (U sample) G) := by
  classical
  by_cases h : Nonempty (unitTorusRayleighTest G)
  · letI := h
    obtain ⟨q, hq⟩ := exists_rayleigh_denseSeq (G := G)
    simp_rw [unitTorusLocalEnergy_eq_iInf_dense hm hτ _ q hq]
    apply Measurable.iInf (ι := ℕ) (δ := Ω)
    intro n
    let p := (q n).1
    change Measurable (fun sample ↦ τ * (graphFreeEnergy m p +
      (⟪p.1, freeCorrection m τ hm hτ p.1 - U sample p.1⟫_ℂ).re))
    have hDiff : Continuous (fun v : UnitTorusL2 ↦ freeCorrection m τ hm hτ p.1 - v) :=
      continuous_const.sub continuous_id
    exact measurable_const.mul (measurable_const.add (Complex.continuous_re.measurable.comp
      ((innerSL ℂ p.1).measurable.comp (hDiff.measurable.comp (hApply p.1)))))
  · letI : IsEmpty (unitTorusRayleighTest G) := not_nonempty_iff.mp h
    simpa only [unitTorusLocalEnergy, iInf, Set.range_eq_empty] using
      (measurable_const (a := sInf (∅ : Set ℝ)) : Measurable (fun _ : Ω ↦ sInf (∅ : Set ℝ)))

theorem unitTorusLocalEnergy_counterterm {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (G : Set UnitTorus) [Nonempty (unitTorusRayleighTest G)] (C : ℝ) :
    unitTorusLocalEnergy m τ hm hτ (U - (C : ℂ) • 1) G =
      unitTorusLocalEnergy m τ hm hτ U G + τ * C := by
  let f (p : unitTorusRayleighTest G) := τ * graphScreenedEnergy m τ hm hτ U p.1
  have hShift (p : unitTorusRayleighTest G) :
      τ * graphScreenedEnergy m τ hm hτ (U - (C : ℂ) • 1) p.1 = f p + τ * C := by
    have hUnit : ‖p.1.1‖ = 1 := p.2.2
    have hInner := norm_sq_eq_re_inner (𝕜 := ℂ) p.1.1
    change ‖p.1.1‖ ^ 2 = (⟪p.1.1, p.1.1⟫_ℂ).re at hInner
    simp only [f, graphScreenedEnergy, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]
    rw [sub_sub_eq_add_sub, add_sub_right_comm, inner_add_right, inner_smul_right,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← hInner, hUnit, one_pow, mul_one]
    ring
  unfold unitTorusLocalEnergy
  simp_rw [hShift]
  have hb : BddBelow (range f) := ⟨_, forall_mem_range.mpr (lowerBound_graphScreenedEnergy hm hτ U)⟩
  have hbC : BddBelow (range (fun p ↦ f p + τ * C)) := by
    obtain ⟨b, hb⟩ := hb
    exact ⟨b + τ * C, forall_mem_range.mpr (fun p ↦ add_le_add_right (hb (mem_range_self p)) _)⟩
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_ciInf fun p ↦ sub_le_iff_le_add.mpr (ciInf_le hbC p)
  · exact le_ciInf fun p ↦ add_le_add_right (ciInf_le hb p) _

end FixedMass
