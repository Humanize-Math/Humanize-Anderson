import Critical.MeanTransport
import Critical.MeanDuhamel
import FixedMass.PhysicalGeneratorBound

/-! A general residual connector. The endpoint decomposition of the fixed-mass
hierarchy applies with no radiality assumption on the heat symbol. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceSplitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceSplitProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000


variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]

theorem connector_at {t : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (H : UnitTorusOperator) (K : UnitTorus → ℂ)
    (hK : Continuous K)
    (hJ : ∀ (ω : Ω) (x y : UnitTorus),
      physicalHeatSmoothedKernel ht (V ω * H * V ω) (x,y) = ∫ z : Pair,
        K (z.1-z.2)*physicalHeatSmoothedKernel ht (V ω) (x,z.1)*
          physicalHeatSmoothedKernel ht (V ω) (z.2,y))
    {D : ℝ} (hD : 0 ≤ D) (X : I → Ω → ℂ) (i : I) (x y : UnitTorus)
    (hX : ∀ j, Measurable (X j)) (hXb : ∀ j ω, ‖X j ω‖ ≤ D)
    (hV : ∀ u, Measurable (fun ω ↦ V ω u)) (hVb : ∀ ω, ‖V ω‖ ≤ D) :
    let Y (ω : Ω) := physicalHeatSmoothedKernel ht (V ω * H * V ω) (x,y)
    let L (z : Pair) (ω : Ω) := K (z.1-z.2)*physicalHeatSmoothedKernel ht (V ω) (x,z.1)
    let R (z : Pair) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (z.2,y)
    uvOrderedCumulant P (update X i Y) = ∫ z, uvOrderedCumulant P (update X i (L z * R z)) := by
  intro Y L R
  let Z := UnitTorus × UnitTorus
  have hL : Measurable (uncurry L) := by
    have h : Measurable (fun p : Z × Ω ↦ K (p.1.1 - p.1.2)) :=
      hK.measurable.comp ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))
    have hMap : Measurable (fun p : Z × Ω ↦ ((x,p.1.1),p.2)) :=
      (measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk measurable_snd
    have hAK : Measurable (fun p : Z × Ω ↦ physicalHeatSmoothedKernel ht (V p.2) (x,p.1.1)) := by
      change Measurable ((fun p : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V p.2) p.1) ∘
        (fun p : Z × Ω ↦ ((x,p.1.1),p.2)))
      exact (measurable_physicalHeatKernelField ht V hV).comp hMap
    change Measurable (fun p : Z × Ω ↦ K (p.1.1 - p.1.2) * physicalHeatSmoothedKernel ht (V p.2) (x,p.1.1))
    exact h.mul hAK
  have hR : Measurable (uncurry R) := by
    have hMap : Measurable (fun p : Z × Ω ↦ ((p.1.2,y),p.2)) :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
    change Measurable ((fun p : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V p.2) p.1) ∘
      (fun p : Z × Ω ↦ ((p.1.2,y),p.2)))
    exact (measurable_physicalHeatKernelField ht V hV).comp hMap
  have hy : Measurable Y := by
    letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
    change Measurable (fun ω ↦ kernelPair (V ω * H * V ω) (physicalHeatVector ht x) (physicalHeatVector ht y))
    exact (innerSL ℂ (physicalHeatVector ht x)).measurable.comp
      (measurable_operator_apply_random V hV (H.measurable.comp (hV (physicalHeatVector ht y))))
  obtain ⟨C,hC,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  obtain ⟨G,hG⟩ := (isCompact_range hK.norm).bddAbove
  have hGK (z : UnitTorus) : ‖K z‖ ≤ G := hG (mem_range_self z)
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans (hGK 0)
  let M := 1 + (D + C * (D * ‖H‖ * D) + G * (C * D) + C * D)
  have hNonneg : 0 ≤ C * (D * ‖H‖ * D) ∧ 0 ≤ G * (C * D) ∧ 0 ≤ C * D := ⟨by positivity,by positivity,by positivity⟩
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hNonneg.1,hNonneg.2.1,hNonneg.2.2,hD]
  have hXM (j : I) (ω : Ω) : ‖X j ω‖ ≤ M := (hXb j ω).trans (by
    dsimp only [M]; linarith only [hNonneg.1,hNonneg.2.1,hNonneg.2.2])
  have hYM (ω : Ω) : ‖Y ω‖ ≤ M := by
    refine (hKer _ _).trans ?_
    have hProduct : ‖V ω * H * V ω‖ ≤ D * ‖H‖ * D := calc
      _ ≤ ‖V ω * H‖ * ‖V ω‖ := norm_mul_le _ _
      _ ≤ D * ‖H‖ * D := mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hVb ω) (norm_nonneg _)))
        (hVb ω) (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left hProduct hC).trans ?_
    dsimp only [M]
    linarith only [hNonneg.2.1,hNonneg.2.2,hD]
  have hLM (z : Z) (ω : Ω) : ‖L z ω‖ ≤ M := by
    change ‖K (z.1 - z.2) * physicalHeatSmoothedKernel ht (V ω) (x,z.1)‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul (hGK _) ((hKer _ _).trans (mul_le_mul_of_nonneg_left (hVb ω) hC))
      (norm_nonneg _) hG₀).trans ?_
    dsimp only [M]; linarith only [hNonneg.1,hNonneg.2.2,hD]
  have hRM (z : Z) (ω : Ω) : ‖R z ω‖ ≤ M := by
    refine ((hKer _ _).trans (mul_le_mul_of_nonneg_left (hVb ω) hC)).trans ?_
    dsimp only [M]; linarith only [hNonneg.1,hNonneg.2.1,hD]
  exact cumulant_eq_integral_product_cumulant (p := P) hM volume X i Y L R hX hy hXM hYM
    hL hR hLM hRM (fun ω => hJ ω x y)

theorem generator_split {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (V : Ω → UnitTorusOperator)
    (H₀ : UnitTorusOperator) (H : UnitTorus → ℂ) (hHc : Continuous H)
    (hJ : ∀ (ω : Ω) (x y : UnitTorus),
      physicalHeatSmoothedKernel ht (V ω * H₀ * V ω) (x,y) = ∫ z : Pair,
        H (z.1-z.2)*physicalHeatSmoothedKernel ht (V ω) (x,z.1)*
          physicalHeatSmoothedKernel ht (V ω) (z.2,y))
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hBound : ∀ ω, ‖V ω‖ ≤ M)
    (i : I) (x : I × Bool → UnitTorus) :
    physicalHeatCumulant P ht (ordinaryGeneratorSlots V (H₀) i) x =
      endpointUpwardSource (physicalUpwardDaughter P ht V i) H x +
        ∑ S ∈ (hierarchyRemaining i).powerset.attach,
          endpointBinarySource (physicalBinaryDaughter (J := {j : I // j ∈ S.1}) P ht V false)
            (physicalBinaryDaughter (J := {j : I // j ∈ hierarchyRemaining i \ S.1}) P ht V true)
            H (x ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2)) := by
  let Z := UnitTorus × UnitTorus
  let X (j : I) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (x (j,false),x (j,true))
  let Y (ω : Ω) := physicalHeatSmoothedKernel ht
    (V ω * H₀ * V ω) (x (i,false),x (i,true))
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
  obtain ⟨A,hA⟩ := (isCompact_range hHc.norm).bddAbove
  have hHb (u : UnitTorus) : ‖H u‖ ≤ A := hA (mem_range_self u)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hHb 0)
  have hLeft : physicalHeatCumulant P ht (ordinaryGeneratorSlots V (H₀) i) x =
      uvOrderedCumulant P (Function.update X i Y) := by
    unfold physicalHeatCumulant
    congr 1
    funext j ω
    by_cases hj : j = i
    · subst j
      simp only [ordinaryGeneratorSlots, Function.update_self, Y]
    · simp only [ordinaryGeneratorSlots, Function.update_of_ne hj, X]
  rw [hLeft, connector_at P ht V H₀ H hHc hJ (add_nonneg hM hB₀ : 0 ≤ M + B)
    X i (x (i,false)) (x (i,true)) (fun j ↦ hK _ _)
    (fun j ω ↦ (hKb ω _).trans (le_add_of_nonneg_left hM))
    hV (fun ω ↦ (hBound ω).trans (le_add_of_nonneg_right hB₀))]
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


variable {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

theorem peeled_at (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (u : Ω) (z y : UnitTorus) :
    physicalHeatSmoothedKernel (peeling x) (V u * connector a x * V u) (z,y) =
      ∫ p : Pair, joiner a x (p.1-p.2)*physicalHeatSmoothedKernel (peeling x) (V u) (z,p.1)*
        physicalHeatSmoothedKernel (peeling x) (V u) (p.2,y) := by
  rw [← h.split]
  have he : Source.raw (peeling x) (D u) =
      Source.triple (peeled a x) (Source.raw (peeling x) (V u)) := by
    rw [h.split,peeled_pair _ _ _ (h.symm u) (hr u)]
  have he' := congrArg (fun f : OffBall.Test => ((f (z,y):ℝ):ℂ)) he
  refine Eq.trans (physicalHeatSmoothedKernel_real_of_conjugation (peeling x) _ (hd u) z y).symm
    (he'.trans ?_)
  change ((∫ p, Source.integrand (Source.raw (peeling x) (V u)) (peeled a x) (z,y) p
    ∂Source.haar : ℝ):ℂ) = _
  rw [← integral_complex_ofReal,Measure.volume_eq_prod]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Source.integrand,Source.raw,ContinuousMap.coe_mk,Complex.ofReal_mul,
    joiner_diff,physicalHeatSmoothedKernel_real_of_conjugation (peeling x) _ (hr u)]
  ring

end Critical.Shield.Alarm.Mass.Force.Mean
