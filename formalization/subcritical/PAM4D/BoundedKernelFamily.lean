import PAM4D.BoundedKernelHilbertSchmidt
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Jointly measurable bounded kernel families produce strongly
measurable families in operator norm. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

variable {X J : Type*} [MeasurableSpace X] [MeasurableSpace J]

theorem complexKernelLp_measurable {ρ : Measure X} [SFinite ρ] [MeasureTheory.IsSeparable ρ]
    [MeasurableSpace (Lp ℂ 2 ρ)] [BorelSpace (Lp ℂ 2 ρ)]
    {K : J × X → ℂ} (hK : Measurable K) (hLp : ∀ j, MemLp (fun x => K (j,x)) 2 ρ) :
    Measurable (fun j => (hLp j).toLp (fun x => K (j,x))) := by
  let F (j : J) := (hLp j).toLp (fun x => K (j,x))
  have hDist (g : Lp ℂ 2 ρ) : Measurable (fun j => dist (F j) g) := by
    have hg : Measurable (g : X → ℂ) := (Lp.stronglyMeasurable g).measurable
    have hI : Measurable (fun j => ∫ x, ‖K (j,x) - g x‖ ^ 2 ∂ρ) :=
      (((hK.sub (hg.comp measurable_snd)).norm.pow_const 2).stronglyMeasurable.integral_prod_right'
        (ν := ρ)).measurable
    have hEq (j : J) : dist (F j) g = Real.sqrt (∫ x, ‖K (j,x) - g x‖ ^ 2 ∂ρ) := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (F j - g)), ← complexL2_integral_norm_sq]
      congr 1
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (F j) g, MemLp.coeFn_toLp (hLp j)] with x hSub hF
      rw [hSub]
      simp only [Pi.sub_apply, show F j x = K (j,x) from hF]
    simpa only [hEq] using hI.sqrt
  classical
  apply measurable_of_isOpen
  intro U hU
  choose r hr hrU using Metric.isOpen_iff.mp hU
  let R (y : Lp ℂ 2 ρ) := if hy : y ∈ U then r y hy else 0
  have hR (y : Lp ℂ 2 ρ) (hy : y ∈ U) : 0 < R y := by simpa [R, hy] using hr y hy
  have hRU (y : Lp ℂ 2 ρ) (hy : y ∈ U) : Metric.ball y (R y) ⊆ U := by
    simpa [R, hy] using hrU y hy
  obtain ⟨t, htU, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun y => Metric.ball y (R y)) (s := U)
    (fun y hy => mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (hR y hy)))
  have he : U = ⋃ y ∈ t, Metric.ball y (R y) :=
    hcover.antisymm (iUnion₂_subset fun y hy => hRU y (htU hy))
  simp only [he, preimage_iUnion]
  exact MeasurableSet.biUnion htc (fun y _ => measurableSet_lt (hDist y) measurable_const)

variable {μ : Measure X} [IsFiniteMeasure μ] [MeasureTheory.IsSeparable (μ.prod μ)]

private theorem kernel_family_slice_measurable {K : J × (X × X) → ℂ} (hK : Measurable K) (j : J) :
    Measurable (fun z : X × X => K (j,z)) :=
  hK.comp (measurable_const.prodMk measurable_id)

omit [MeasureTheory.IsSeparable (μ.prod μ)] in
private theorem kernel_family_slice_memLp {K : J × (X × X) → ℂ} (hK : Measurable K)
    {B : J → ℝ} (hB : ∀ j z, ‖K (j,z)‖ ≤ B j) (j : J) :
    MemLp (fun z => K (j,z)) 2 (μ.prod μ) :=
  MemLp.of_bound (kernel_family_slice_measurable hK j).aestronglyMeasurable (B j) (.of_forall (hB j))

/-- Every jointly measurable pointwise bounded family of kernels gives
an operator-norm strongly measurable family on physical L². -/
theorem stronglyMeasurable_boundedIntegralKernelOperator_family {K : J × (X × X) → ℂ}
    (hK : Measurable K) {B : J → ℝ} (hB₀ : ∀ j, 0 ≤ B j) (hB : ∀ j z, ‖K (j,z)‖ ≤ B j) :
    StronglyMeasurable (fun j => boundedIntegralKernelOperator (μ := μ)
      (kernel_family_slice_measurable hK j) (hB₀ j) (hB j)) := by
  letI : MeasurableSpace (Lp ℂ 2 (μ.prod μ)) := borel (Lp ℂ 2 (μ.prod μ))
  letI : BorelSpace (Lp ℂ 2 (μ.prod μ)) := ⟨rfl⟩
  let hLp := kernel_family_slice_memLp (μ := μ) hK hB
  let A (j : J) := (hLp j).toLp (fun z => K (j,z))
  let T (j : J) := boundedIntegralKernelOperator (μ := μ)
    (kernel_family_slice_measurable hK j) (hB₀ j) (hB j)
  have hA : Measurable A := complexKernelLp_measurable hK hLp
  have hT (i j : J) : dist (T i) (T j) ≤ dist (A i) (A j) := by
    rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (A i - A j)),
      ← complexL2_integral_norm_sq]
    unfold T
    rw [boundedIntegralKernelOperator_sub]
    refine (boundedIntegralKernelOperator_hilbertSchmidt_bound _ _ _).trans_eq ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A i) (A j), MemLp.coeFn_toLp (hLp i), MemLp.coeFn_toLp (hLp j)] with z hz hi hj
    change ‖K (i,z) - K (j,z)‖ ^ 2 = ‖(A i - A j) z‖ ^ 2
    rw [hz]
    simp only [Pi.sub_apply, show A i z = K (i,z) from hi, show A j z = K (j,z) from hj]
  let jOf (v : range A) := Classical.choose v.2
  have hChoice (v : range A) : A (jOf v) = v.1 := Classical.choose_spec v.2
  let G (v : range A) := T (jOf v)
  have hG : LipschitzWith 1 G := LipschitzWith.of_dist_le_mul fun x y => by
    have h := hT (jOf x) (jOf y)
    rw [hChoice, hChoice] at h
    simpa only [G, NNReal.coe_one, one_mul] using h
  let a (j : J) : range A := ⟨A j, mem_range_self j⟩
  have ha : Measurable a := hA.subtype_mk
  have hEq (j : J) : G (a j) = T j := by
    apply dist_eq_zero.mp
    have h := hT (jOf (a j)) j
    rw [hChoice] at h
    exact le_antisymm (h.trans_eq (dist_self _)) dist_nonneg
  letI : SecondCountableTopology (range A) := inferInstance
  have hGS : StronglyMeasurable G := hG.continuous.stronglyMeasurable
  have hFun : G ∘ a = T := funext hEq
  change StronglyMeasurable T
  rw [← hFun]
  exact hGS.comp_measurable ha

end PAM4D
