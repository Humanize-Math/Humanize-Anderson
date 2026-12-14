import FixedMass.PhysicalInverseGaussian

/-! Independence of the white-noise data in separated regions, used
when approximating the effective field by local inputs. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

noncomputable section
namespace FixedMass

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ρ : Measure X} {P : Measure Ω} [IsProbabilityMeasure P]

theorem whiteNoise_orthogonal_two_families (W : WhiteNoiseLaw ρ P)
    {I J : Type*} [Fintype I] [Fintype J] (f : I → Lp ℝ 2 ρ) (g : J → Lp ℝ 2 ρ)
    (hOrth : ∀ i j, ⟪f i, g j⟫_ℝ = 0) :
    IndepFun (fun ω i ↦ W.evaluate (f i) ω) (fun ω j ↦ W.evaluate (g j) ω) P := by
  classical
  let a (ω : Ω) (i : I) := W.evaluate (f i) ω
  let b (ω : Ω) (j : J) := W.evaluate (g j) ω
  have ha : Measurable a := measurable_pi_lambda _ fun i ↦ W.measurable_evaluate (f i)
  have hb : Measurable b := measurable_pi_lambda _ fun j ↦ W.measurable_evaluate (g j)
  apply (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable).2
  let μ := P.map (fun ω ↦ (a ω, b ω))
  let ν := (P.map a).prod (P.map b)
  let pack (x : (I → ℝ) × (J → ℝ)) : EuclideanSpace ℝ (I ⊕ J) :=
    (WithLp.equiv 2 ((I ⊕ J) → ℝ)).symm (Sum.elim x.1 x.2)
  let unpack (x : EuclideanSpace ℝ (I ⊕ J)) : (I → ℝ) × (J → ℝ) :=
    (fun i ↦ x (Sum.inl i), fun j ↦ x (Sum.inr j))
  have hP (x : (I → ℝ) × (J → ℝ)) : unpack (pack x) = x := rfl
  have hp : Measurable pack := by
    apply (PiLp.continuous_equiv_symm 2 (fun _ : I ⊕ J ↦ ℝ)).measurable.comp
    refine measurable_pi_lambda _ ?_
    intro i
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hUn : Measurable unpack := by
    have h := (PiLp.continuous_equiv 2 (fun _ : I ⊕ J ↦ ℝ)).measurable
    exact (measurable_pi_lambda _ fun i ↦ (measurable_pi_apply (Sum.inl i)).comp h).prodMk
      (measurable_pi_lambda _ fun j ↦ (measurable_pi_apply (Sum.inr j)).comp h)
  have hLaw : μ.map pack = ν.map pack := by
    apply Measure.ext_of_charFun
    funext t
    let c : Lp ℝ 2 ρ := ∑ j, t (Sum.inr j) • g j
    let B (y : J → ℝ) := ∑ j, t (Sum.inr j) * y j
    let Q (x : (I → ℝ) × ℝ) := Complex.exp
      (((((∑ i, t (Sum.inl i) * x.1 i) + x.2) : ℝ) : ℂ) * Complex.I)
    let mapB (x : (I → ℝ) × (J → ℝ)) : (I → ℝ) × ℝ := (x.1, B x.2)
    have hBm : Measurable B :=
      Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    have hm : Measurable mapB := measurable_fst.prodMk (hBm.comp measurable_snd)
    have hc : ∀ i, ⟪f i, c⟫_ℝ = 0 := by
      intro i
      simp [c, inner_sum, real_inner_smul_right, hOrth]
    have hJoint : μ.map mapB = ν.map mapB := by
      have hμ : μ.map mapB = P.map (fun ω ↦ (a ω, B (b ω))) :=
        Measure.map_map hm (ha.prodMk hb)
      have hν : ν.map mapB = (P.map a).prod (P.map (fun ω ↦ B (b ω))) := by
        change ((P.map a).prod (P.map b)).map (Prod.map id B) = _
        rw [← Measure.map_prod_map _ _ measurable_id hBm, Measure.map_id, Measure.map_map hBm hb]
        rfl
      have hB : (fun ω ↦ B (b ω)) =ᵐ[P] W.evaluate c :=
        W.ae_evaluate_finset_smul Finset.univ (fun j ↦ t (Sum.inr j)) g
      rw [hμ, hν, Measure.map_congr hB]
      have hPair : (fun ω ↦ (a ω, B (b ω))) =ᵐ[P] fun ω ↦ (a ω, W.evaluate c ω) :=
        hB.mono fun ω h ↦ congrArg (fun y ↦ (a ω, y)) h
      rw [Measure.map_congr hPair]
      exact whiteNoise_orthogonal_finite_prod W f c hc
    have hCont : Continuous (fun x : EuclideanSpace ℝ (I ⊕ J) ↦
        Complex.exp ((⟪x,t⟫_ℝ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const)
    have hQc : Continuous Q := by
      have hA : Continuous (fun x : (I → ℝ) × ℝ ↦ ∑ i, t (Sum.inl i) * x.1 i) :=
        continuous_finset_sum _ (fun i _ ↦ continuous_const.mul ((continuous_apply i).comp continuous_fst))
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (hA.add continuous_snd)).mul continuous_const)
    have hPack (x : (I → ℝ) × (J → ℝ)) :
        Complex.exp ((⟪pack x, t⟫_ℝ : ℂ) * Complex.I) = Q (mapB x) := by
      simp [pack, Q, mapB, B, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
    change (∫ x, Complex.exp ((⟪x,t⟫_ℝ : ℂ) * Complex.I) ∂μ.map pack) =
      ∫ x, Complex.exp ((⟪x,t⟫_ℝ : ℂ) * Complex.I) ∂ν.map pack
    rw [integral_map hp.aemeasurable hCont.aestronglyMeasurable,
      integral_map (μ := ν) hp.aemeasurable hCont.aestronglyMeasurable]
    simp_rw [hPack, ← integral_map hm.aemeasurable hQc.aestronglyMeasurable, hJoint]
  have h := congrArg (Measure.map unpack) hLaw
  rwa [Measure.map_map hUn hp, Measure.map_map hUn hp, show unpack ∘ pack = id from funext hP,
    Measure.map_id, Measure.map_id] at h

theorem whiteNoise_disjoint_region_families (W : WhiteNoiseLaw ρ P)
    {I J : Type*} [Fintype I] [Fintype J] (f : I → Lp ℝ 2 ρ) (g : J → Lp ℝ 2 ρ)
    {A B : Set X} (hAB : Disjoint A B)
    (hf : ∀ i, ∀ᵐ x ∂ρ, x ∉ A → f i x = 0) (hg : ∀ j, ∀ᵐ x ∂ρ, x ∉ B → g j x = 0) :
    IndepFun (fun ω i ↦ W.evaluate (f i) ω) (fun ω j ↦ W.evaluate (g j) ω) P := by
  apply whiteNoise_orthogonal_two_families W f g
  intro i j
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf i, hg j] with x hx hy
  by_cases h : x ∈ A
  · rw [hy (disjoint_left.mp hAB h), inner_zero_right]
    rfl
  · rw [hx h, inner_zero_left]
    rfl

omit [MeasurableSpace Ω] in
private theorem comap_realFamily_eq_iSup {I : Type*} (f : Ω → I → ℝ) :
    MeasurableSpace.comap f inferInstance =
      ⨆ i : I, MeasurableSpace.comap (fun sample ↦ f sample i) inferInstance := by
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]

private def finiteFamilySpace {I : Type*} (f : Ω → I → ℝ) (s : Finset I) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun sample (i : s) ↦ f sample i) inferInstance

omit [MeasurableSpace Ω] in
private theorem finiteFamilySpace_mono {I : Type*} (f : Ω → I → ℝ) {s t : Finset I} (hst : s ⊆ t) :
    finiteFamilySpace f s ≤ finiteFamilySpace f t := by
  simp_rw [finiteFamilySpace, comap_realFamily_eq_iSup]
  exact iSup_le fun i ↦ le_iSup_of_le (⟨i.1, hst i.2⟩ : t) le_rfl

omit [MeasurableSpace Ω] in
private theorem comap_realFamily_eq_iSup_finite {I : Type*} (f : Ω → I → ℝ) :
    MeasurableSpace.comap f inferInstance = ⨆ s : Finset I, finiteFamilySpace f s := by
  classical
  simp_rw [finiteFamilySpace, comap_realFamily_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun i ↦ le_iSup_of_le ({i} : Finset I) ?_
    exact le_iSup_of_le (⟨i, Finset.mem_singleton_self i⟩ : (↑({i} : Finset I) : Set I)) le_rfl
  · exact iSup_le fun s ↦ iSup_le fun i ↦ le_iSup_of_le i.1 le_rfl

omit [MeasurableSpace Ω] in
private theorem finiteFamilySpace_directed {I : Type*} (a : Ω → I → ℝ) :
    Directed (· ≤ ·) (finiteFamilySpace a) := by
  classical
  intro s t
  exact ⟨s ∪ t, finiteFamilySpace_mono a Finset.subset_union_left,
    finiteFamilySpace_mono a Finset.subset_union_right⟩

theorem indepFun_realFamily_of_finset {I J : Type*} (f : Ω → I → ℝ) (g : Ω → J → ℝ)
    (hf : ∀ i, Measurable (fun sample ↦ f sample i)) (hg : ∀ j, Measurable (fun sample ↦ g sample j))
    (hFin : ∀ (s : Finset I) (t : Finset J),
      IndepFun (fun sample (i : s) ↦ f sample i) (fun sample (j : t) ↦ g sample j) P) :
    IndepFun f g P := by
  classical
  have hF (s : Finset I) : finiteFamilySpace f s ≤ (inferInstance : MeasurableSpace Ω) :=
    (measurable_pi_lambda _ fun i : s ↦ hf i.1).comap_le
  have hG (t : Finset J) : finiteFamilySpace g t ≤ (inferInstance : MeasurableSpace Ω) :=
    (measurable_pi_lambda _ fun j : t ↦ hg j.1).comap_le
  change Indep (MeasurableSpace.comap f inferInstance) (MeasurableSpace.comap g inferInstance) P
  rw [comap_realFamily_eq_iSup_finite, comap_realFamily_eq_iSup_finite]
  refine indep_iSup_of_directed_le (fun s ↦ ?_) hF (iSup_le hG) (finiteFamilySpace_directed f)
  exact (indep_iSup_of_directed_le (fun t ↦ (hFin s t).symm) hG (hF s) (finiteFamilySpace_directed g)).symm

theorem whiteNoise_disjoint_region_data (W : WhiteNoiseLaw ρ P)
    {I J : Type*} (f : I → Lp ℝ 2 ρ) (g : J → Lp ℝ 2 ρ)
    {A B : Set X} (hAB : Disjoint A B)
    (hf : ∀ i, ∀ᵐ x ∂ρ, x ∉ A → f i x = 0) (hg : ∀ j, ∀ᵐ x ∂ρ, x ∉ B → g j x = 0) :
    IndepFun (fun ω i ↦ W.evaluate (f i) ω) (fun ω j ↦ W.evaluate (g j) ω) P := by
  refine indepFun_realFamily_of_finset _ _ (fun i ↦ W.measurable_evaluate (f i))
    (fun j ↦ W.measurable_evaluate (g j)) (fun s t ↦ ?_)
  exact whiteNoise_disjoint_region_families W (fun i : s ↦ f i.1) (fun j : t ↦ g j.1)
    hAB (fun i ↦ hf i.1) (fun j ↦ hg j.1)

end FixedMass
