import FixedMass.DistributionLaw
import FixedMass.PhysicalInverseGaussian
import FixedMass.QuadraticTightnessBoundary
import FixedMass.QuadraticTightnessSynthesis

/-! The original real boundary estimate on the physical white-noise
space, including the mixed linear test of that same noise. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ComplexConjugate ContinuousMap InnerProductSpace Topology

namespace FixedMass

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev ResidualDomain : Type := UnitTorus ⊕ (PUnit : Type)

local instance : SecondCountableTopology (PUnit : Type) where
  is_open_generated_countable := ⟨{univ}, countable_singleton _, Subsingleton.elim _ _⟩

local instance : SecondCountableTopology ResidualDomain := by
  change SecondCountableTopology (UnitTorus ⊕ PUnit)
  infer_instance

local instance : WeaklyLocallyCompactSpace ResidualDomain :=
  ⟨fun _ ↦ ⟨univ, isCompact_univ, univ_mem⟩⟩

local instance : LocallyCompactSpace ResidualDomain :=
  WeaklyLocallyCompactSpace.locallyCompactSpace

private def packResidual (p : C(UnitTorus, ℂ) × ℂ) : C(ResidualDomain, ℂ) :=
  ⟨Sum.elim p.1 (fun _ ↦ p.2), p.1.continuous.sumElim continuous_const⟩

private theorem continuous_packResidual : Continuous packResidual := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let e : (C(UnitTorus, ℂ) × ℂ) × ResidualDomain ≃ₜ
      ((C(UnitTorus, ℂ) × ℂ) × UnitTorus) ⊕ ((C(UnitTorus, ℂ) × ℂ) × PUnit) :=
    Homeomorph.prodSumDistrib
  have hL : Continuous (fun p : (C(UnitTorus, ℂ) × ℂ) × UnitTorus ↦ p.1.1 p.2) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hR : Continuous (fun p : (C(UnitTorus, ℂ) × ℂ) × PUnit ↦ p.1.2) :=
    continuous_snd.comp continuous_fst
  convert (hL.sumElim hR).comp e.continuous using 1
  funext p
  rcases p with ⟨q, x | x⟩ <;> rfl

private def unpackResidual (p : C(ResidualDomain, ℂ)) : C(UnitTorus, ℂ) × ℂ :=
  (p.comp ⟨Sum.inl, continuous_inl⟩, p (Sum.inr PUnit.unit))

private theorem continuous_unpackResidual : Continuous unpackResidual :=
  (ContinuousMap.continuous_precomp ⟨Sum.inl, continuous_inl⟩).prodMk
    (continuous_eval.comp (continuous_id.prodMk continuous_const))

private def residualHomeomorph : C(ResidualDomain, ℂ) ≃ₜ C(UnitTorus, ℂ) × ℂ where
  toFun := unpackResidual
  invFun := packResidual
  left_inv p := by
    ext x
    rcases x with x | x
    · rfl
    · cases x
      rfl
  right_inv p := rfl
  continuous_toFun := continuous_unpackResidual
  continuous_invFun := continuous_packResidual

local instance : MeasurableSpace C(ResidualDomain, ℂ) := borel _
local instance : BorelSpace C(ResidualDomain, ℂ) := ⟨rfl⟩
local instance : PolishSpace C(ResidualDomain, ℂ) :=
  residualHomeomorph.isClosedEmbedding.polishSpace
local instance : StandardBorelSpace C(ResidualDomain, ℂ) where
  polish := ⟨inferInstance, ⟨rfl⟩, residualHomeomorph.isClosedEmbedding.polishSpace⟩

private theorem whiteNoise_orthogonal_continuous_scalar_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (c d : RealTorusL2) (f : UnitTorus → RealTorusL2)
    (rest : Ω → C(UnitTorus, ℂ)) (hrest : Measurable rest)
    (hRestVer : ∀ x, (fun ω ↦ rest ω x) =ᵐ[P] fun ω ↦ (W.evaluate (f x) ω : ℂ))
    (hOrth : ∀ x, ⟪f x,c⟫_ℝ = 0) (hd : ⟪d,c⟫_ℝ = 0) :
    P.map (fun ω ↦ ((rest ω, W.evaluate d ω), W.evaluate c ω)) =
      (P.map (fun ω ↦ (rest ω, W.evaluate d ω))).prod (P.map (W.evaluate c)) := by
  let r (ω : Ω) : C(ResidualDomain, ℂ) := packResidual (rest ω, (W.evaluate d ω : ℂ))
  let v : ResidualDomain → RealTorusL2 := Sum.elim f (fun _ ↦ d)
  let decode (q : C(ResidualDomain, ℂ)) := ((unpackResidual q).1, (unpackResidual q).2.re)
  have hr : Measurable r := continuous_packResidual.measurable.comp
    (hrest.prodMk (Complex.continuous_ofReal.measurable.comp (W.measurable_evaluate d)))
  have hv : ∀ x, (fun ω ↦ r ω x) =ᵐ[P] fun ω ↦ (W.evaluate (v x) ω : ℂ) := by
    rintro (x | x)
    · exact hRestVer x
    · exact EventuallyEq.rfl
  have ho : ∀ x, ⟪v x,c⟫_ℝ = 0 := by
    rintro (x | x)
    · exact hOrth x
    · exact hd
  have hProd := whiteNoise_orthogonal_continuous_prod W c v r hr hv ho
  have hD : Measurable decode := continuous_unpackResidual.measurable.fst.prodMk
    (Complex.continuous_re.measurable.comp continuous_unpackResidual.measurable.snd)
  have hMap := congrArg (Measure.map (Prod.map decode (id : ℝ → ℝ))) hProd
  rw [Measure.map_map (hD.prodMap measurable_id) (hr.prodMk (W.measurable_evaluate c)),
    ← Measure.map_prod_map _ _ hD measurable_id, Measure.map_map hD hr, Measure.map_id] at hMap
  simpa only [Function.comp_def, Prod.map_apply, id_eq, decode, r, residualHomeomorph,
    unpackResidual, packResidual, Complex.ofReal_re, ContinuousMap.comp, ContinuousMap.coe_mk,
    Sum.elim_inr, Sum.elim_inl] using hMap

section PhysicalNoise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private abbrev constantTest : RealTorusL2 := torusConstantNoiseTest 1

private theorem norm_constantTest : ‖constantTest‖ = 1 := by
  have h := torusConstantNoiseTest_inner_self (L := 1)
  change ⟪constantTest,constantTest⟫_ℝ = 1 at h
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg constantTest]

private def boundaryResidualPotential (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (φ : UnitTorusMollifier) (ε : ℝ) (ω : Ω) : C(UnitTorus, ℂ) :=
  φ.sample W ε ω - ContinuousMap.const UnitTorus (W.evaluate constantTest ω : ℂ)

private theorem measurable_boundaryResidualPotential (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (φ : UnitTorusMollifier) (ε : ℝ) : Measurable (boundaryResidualPotential W φ ε) := by
  have h := continuous_fst.sub (continuous_unitTorusConstantNoise.comp continuous_snd)
  exact h.measurable.comp ((φ.measurable_sample W ε).prodMk (W.measurable_evaluate constantTest))

private def boundaryResidualLinear (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (h : RealTorusL2) (offset : ℝ) (ω : Ω) : ℝ :=
  W.evaluate (h - ⟪h,constantTest⟫_ℝ • constantTest) ω + offset

private theorem measurable_boundaryResidualLinear (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (h : RealTorusL2) (offset : ℝ) : Measurable (boundaryResidualLinear W h offset) :=
  (W.measurable_evaluate _).add measurable_const

private theorem boundaryResidualPotential_real (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (φ : UnitTorusMollifier) (ε : ℝ) (ω : Ω) (x : UnitTorus) :
    conj (boundaryResidualPotential W φ ε ω x) = boundaryResidualPotential W φ ε ω x := by
  apply Complex.ext
  · simp [boundaryResidualPotential]
  · simp [boundaryResidualPotential, φ.sample_real]

private theorem boundaryResidualLinear_add_constant_ae
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (h : RealTorusL2) (offset : ℝ) :
    (fun ω ↦ boundaryResidualLinear W h offset ω + ⟪h,constantTest⟫_ℝ * W.evaluate constantTest ω)
      =ᵐ[P] fun ω ↦ W.evaluate h ω + offset := by
  let a := ⟪h,constantTest⟫_ℝ
  have hMul := W.ae_evaluate_finset_smul (Finset.univ : Finset (Fin 1))
    (fun _ ↦ a) (fun _ ↦ constantTest)
  simp only [Fin.sum_univ_one] at hMul
  have hSub := W.ae_evaluate_sub h (a • constantTest)
  filter_upwards [hMul, hSub] with ω hm hs
  change a * W.evaluate constantTest ω = W.evaluate (a • constantTest) ω at hm
  change W.evaluate h ω - W.evaluate (a • constantTest) ω =
    W.evaluate (h - a • constantTest) ω at hs
  change W.evaluate (h - a • constantTest) ω + offset + a * W.evaluate constantTest ω =
    W.evaluate h ω + offset
  linarith

private theorem boundaryResidual_jointLaw [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    (ε : ℝ) (hε : 0 < ε) (h : RealTorusL2) (offset : ℝ) :
    let R (ω : Ω) := (boundaryResidualPotential W φ ε ω, boundaryResidualLinear W h offset ω)
    P.map (fun ω ↦ (R ω, W.evaluate constantTest ω)) = (P.map R).prod (gaussianReal 0 1) := by
  let rest := boundaryResidualPotential W φ ε
  let z := W.evaluate constantTest
  let a := ⟪h,constantTest⟫_ℝ
  let d := h - a • constantTest
  let c := constantTest
  let f (x : UnitTorus) :=
    microscopicNoiseTest hε φ.radius_nonneg φ.smooth.continuous.measurable φ.support φ.bounded x - c
  have hz : Measurable z := W.measurable_evaluate c
  have hM : Measurable (fun ω ↦ (rest ω, W.evaluate d ω)) :=
    (measurable_boundaryResidualPotential W φ ε).prodMk (W.measurable_evaluate d)
  have hVer (x : UnitTorus) :
      (fun ω ↦ rest ω x) =ᵐ[P] fun ω ↦ (W.evaluate (f x) ω : ℂ) := by
    filter_upwards [φ.sample_ae W hε x, W.ae_evaluate_sub
      (microscopicNoiseTest hε φ.radius_nonneg φ.smooth.continuous.measurable φ.support φ.bounded x) c]
      with ω hx hS
    change (φ.sample W ε ω) x = _ at hx
    simp only [rest, boundaryResidualPotential, ContinuousMap.sub_apply, ContinuousMap.const_apply,
      hx, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal hS
  have hOrth (x : UnitTorus) : ⟪f x,c⟫_ℝ = 0 := by
    have hF := (real_inner_comm _ _).trans
      (unitTorusConstant_inner_microscopicNoiseTest hε φ.radius_nonneg
        (φ.smooth.of_le (by simp)) φ.support φ.bounded φ.mass x)
    dsimp only [f]
    rw [inner_sub_left, hF, real_inner_self_eq_norm_sq, norm_constantTest, one_pow, sub_self]
  have hd : ⟪d,c⟫_ℝ = 0 := by
    dsimp only [d]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_constantTest, one_pow, mul_one]
    exact sub_self _
  have hLaw := whiteNoise_orthogonal_continuous_scalar_prod W c d f rest
    (measurable_boundaryResidualPotential W φ ε) hVer hOrth hd
  rw [whiteNoise_eval_unitLaw W c norm_constantTest, uvNormalMeasure_eq_gaussian] at hLaw
  let T (p : C(UnitTorus, ℂ) × ℝ) := (p.1, p.2 + offset)
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.add measurable_const)
  have hMap := congrArg (Measure.map (Prod.map T (id : ℝ → ℝ))) hLaw
  rw [Measure.map_map (hT.prodMap measurable_id) (hM.prodMk hz),
    ← Measure.map_prod_map _ _ hT measurable_id, Measure.map_map hT hM, Measure.map_id] at hMap
  exact hMap

end PhysicalNoise

/-- Boundary comparison for the literal original physical resolvent on the
same white-noise samples. This includes any real Haar-L² noise test and an
arbitrary deterministic phase offset, so it applies to the mixed finite
characteristic-function directions. -/
theorem norm_actual_originalResolvent_boundary_le
    {Ω I : Type*} [MeasurableSpace Ω] (p : ProbabilityMeasure Ω)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m)
    (strength : ℝ) (hstrength : 0 < strength) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (counterterm : ℝ) (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : RealTorusL2) (offset : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let g := coupling strength ε
    let S (z : ℂ) (ω : Ω) := fixedMassResolventPhase m hm strength ε counterterm z g s w f
      (φ.sample W ε ω, W.evaluate h ω + offset)
    ‖(∫ ω, S ((σ : ℂ) * Complex.I) ω ∂(p : Measure Ω)) - ∫ ω, S 0 ω ∂(p : Measure Ω)‖ ≤
      (σ / g) * (boundaryGaussianFirstAbs + |⟪h,torusConstantNoiseTest 1⟫_ℝ|) := by
  let g := coupling strength ε
  let a := ⟪h,constantTest⟫_ℝ
  let Z := W.evaluate constantTest
  let R (ω : Ω) := (boundaryResidualPotential W φ ε ω, boundaryResidualLinear W h offset ω)
  let S (z : ℂ) (ω : Ω) := fixedMassResolventPhase m hm strength ε counterterm z g s w f
    (φ.sample W ε ω, W.evaluate h ω + offset)
  let G (z : ℂ) (q : (C(UnitTorus, ℂ) × ℝ) × ℝ) :=
    Complex.exp (((a * q.2 : ℝ) : ℂ) * Complex.I) *
      fixedMassResolventPhase m hm strength ε counterterm z g s w f
        (q.1.1 + ContinuousMap.const UnitTorus (q.2 : ℂ), q.1.2)
  have hg : 0 < g := div_pos hstrength (Real.sqrt_pos.mpr
    (Real.log_pos ((one_lt_div hε).2 hε₁)))
  have hR : Measurable R := (measurable_boundaryResidualPotential W φ ε).prodMk
    (measurable_boundaryResidualLinear W h offset)
  have hZ : Measurable Z := W.measurable_evaluate constantTest
  let ν := p.map hR.aemeasurable
  let μ := (ν : Measure (C(UnitTorus, ℂ) × ℝ)).prod (gaussianReal 0 1)
  have hμ : (p : Measure Ω).map (fun ω ↦ (R ω, Z ω)) = μ :=
    boundaryResidual_jointLaw W φ ε hε h offset
  have hRealSet : MeasurableSet {q : C(UnitTorus, ℂ) × ℝ | ∀ x, conj (q.1 x) = q.1 x} := by
    have hC (x : UnitTorus) : Continuous (fun q : C(UnitTorus, ℂ) × ℝ ↦ q.1 x) :=
      continuous_eval.comp (continuous_fst.prodMk continuous_const)
    refine IsClosed.measurableSet ?_
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq (Complex.continuous_conj.comp (hC x)) (hC x)
  have hReal : ∀ᵐ q ∂(ν : Measure (C(UnitTorus, ℂ) × ℝ)), ∀ x, conj (q.1 x) = q.1 x :=
    (ae_map_iff hR.aemeasurable hRealSet).2 (ae_of_all _ (boundaryResidualPotential_real W φ ε))
  have hGMeas (u : ℂ) : Measurable (G u) := by
    have hArg : Continuous (fun q : (C(UnitTorus, ℂ) × ℝ) × ℝ ↦
        (q.1.1 + ContinuousMap.const UnitTorus (q.2 : ℂ), q.1.2)) :=
      ((continuous_fst.comp continuous_fst).add
        (continuous_unitTorusConstantNoise.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)
    refine Measurable.mul ?_ ((measurable_fixedMassResolventPhase m hm strength ε counterterm
      u g s w f).comp hArg.measurable)
    exact (by fun_prop : Continuous (fun q : (C(UnitTorus, ℂ) × ℝ) × ℝ ↦
      Complex.exp (((a * q.2 : ℝ) : ℂ) * Complex.I))).measurable
  have hPull (u : ℂ) : (∫ q, G u q ∂μ) = ∫ ω, S u ω ∂(p : Measure Ω) := by
    rw [← hμ, integral_map (hR.prodMk hZ).aemeasurable (hGMeas u).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [boundaryResidualLinear_add_constant_ae W h offset] with ω hω
    have hNoise : (R ω).1 + ContinuousMap.const UnitTorus (Z ω : ℂ) = φ.sample W ε ω :=
      sub_add_cancel _ _
    have hPhase : (R ω).2 + a * Z ω = W.evaluate h ω + offset := hω
    change G u (R ω, Z ω) = S u ω
    dsimp only [G, S]
    rw [hNoise, fixedMassResolventPhase, fixedMassResolventPhase, ← Complex.exp_add, ← hPhase,
      Complex.ofReal_add]
    congr 1
    ring
  have hBound := norm_originalResolvent_boundary_prod_le m hm strength ε counterterm
    s w f hw ν hReal hg a hσ
  change ‖(∫ q, G ((σ : ℂ) * Complex.I) q ∂μ) - ∫ q, G 0 q ∂μ‖ ≤
    (σ / g) * (boundaryGaussianFirstAbs + |a|) at hBound
  rwa [hPull, hPull] at hBound

theorem coupling_tendsto_real_cutoff_zero (strength : ℝ) :
    Tendsto (coupling strength) cutoffFilter (𝓝 0) := by
  have hL : Tendsto (fun ε : ℝ ↦ -Real.log ε) cutoffFilter atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hS : Tendsto (fun ε : ℝ ↦ Real.sqrt (-Real.log ε)) cutoffFilter atTop := by
    refine tendsto_atTop.2 fun R ↦ ?_
    filter_upwards [hL.eventually_ge_atTop ((max 0 R)^2)] with ε he
    exact (le_max_right 0 R).trans
      ((Real.sqrt_sq (le_max_left 0 R)).symm.le.trans (Real.sqrt_le_sqrt he))
  change Tendsto (fun ε ↦ coupling strength ε) cutoffFilter (𝓝 0)
  simpa only [coupling, logCutoff, one_div, one_mul, Real.log_inv, Function.comp_apply,
    div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hS).const_mul strength

theorem coupling_eventually_pos_real_cutoff {strength : ℝ} (hstrength : 0 < strength) :
    ∀ᶠ ε in cutoffFilter, 0 < coupling strength ε := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with ε hε hε₁
  exact div_pos hstrength (Real.sqrt_pos.mpr (Real.log_pos ((one_lt_div hε).2 hε₁)))

/-- In the manuscript's choice σ = g², the original real boundary
error tends to zero as the cutoff tends to zero. -/
theorem tendsto_actual_originalResolvent_boundary_g_sq
    {Ω I : Type*} [MeasurableSpace Ω] (p : ProbabilityMeasure Ω)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m)
    (strength : ℝ) (hstrength : 0 < strength) (C : ℝ → ℝ)
    (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : RealTorusL2) (offset : ℝ → ℝ) :
    let S (ε : ℝ) (z : ℂ) (ω : Ω) :=
      fixedMassResolventPhase m hm strength ε (C ε) z (coupling strength ε) s w f
        (φ.sample W ε ω, W.evaluate h ω + offset ε)
    Tendsto (fun ε ↦ ‖(∫ ω, S ε 0 ω ∂(p : Measure Ω)) -
      ∫ ω, S ε (((coupling strength ε ^ 2 : ℝ) : ℂ) * Complex.I) ω ∂(p : Measure Ω)‖)
      cutoffFilter (𝓝 0) := by
  dsimp only
  have hLim : Tendsto (fun ε ↦ coupling strength ε *
      (boundaryGaussianFirstAbs + |⟪h,constantTest⟫_ℝ|)) cutoffFilter (𝓝 0) := by
    have hL := (coupling_tendsto_real_cutoff_zero strength).mul_const
      (boundaryGaussianFirstAbs + |⟪h,constantTest⟫_ℝ|)
    simpa only [zero_mul] using hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with ε hε hε₁
  have hg : 0 < coupling strength ε :=
    div_pos hstrength (Real.sqrt_pos.mpr (Real.log_pos ((one_lt_div hε).2 hε₁)))
  have hσ := sq_pos_of_pos hg
  rw [norm_sub_rev]
  simpa only [pow_two, mul_div_cancel_right₀ _ hg.ne'] using
    norm_actual_originalResolvent_boundary_le p W φ m hm strength hstrength ε hε hε₁
      (C ε) s w f hw h (offset ε) hσ

/-- Literal deterministic centering removed by the normalization in the
manuscript, expressed as the real phase of the free Green terms. -/
def originalResolventCentering {I : Type*} (m : ℝ) (hm : 0 < m)
    (strength ε : ℝ) (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2) : ℝ :=
  -(coupling strength ε)⁻¹ * ∑ i ∈ s, w i * (⟪f i, bareGreen m hm (f i)⟫_ℂ).re

/-- At the real axis, the centered physical phase is exactly the tested
characteristic function of the canonical normalized resolvent pairings. -/
theorem testedCharacteristic_normalizedMatrix_eq_originalResolventPhase
    {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m) (strength ε C : ℝ)
    (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2) (h : RealTorusL2) :
    testedCharacteristic P (fun ω ↦ W.evaluate h ω + ∑ i ∈ s,
      w i * normalizedMatrix m strength ε hm
        (fixedMassInverseVersion m hm strength ε C (φ.sample W ε ω)) (f i) (f i)) 1 =
    ∫ ω, fixedMassResolventPhase m hm strength ε C 0 (coupling strength ε) s w f
      (φ.sample W ε ω, W.evaluate h ω + originalResolventCentering m hm strength ε s w f) ∂P := by
  unfold testedCharacteristic
  apply integral_congr_ae
  refine ae_of_all _ fun ω ↦ ?_
  let g := coupling strength ε
  let U := φ.sample W ε ω
  let R := fixedMassInverseVersion m hm strength ε C U
  let r (i : I) := (⟪f i, R (f i)⟫_ℂ).re
  let b (i : I) := (⟪f i, bareGreen m hm (f i)⟫_ℂ).re
  have hReal (x : UnitTorus) : conj (U x) = U x :=
    Complex.conj_eq_iff_im.mpr (φ.sample_real W ε ω x)
  have hPair (i : I) : ⟪f i, R (f i)⟫_ℂ = (r i : ℂ) := by
    apply Complex.ext
    · simp [r]
    · exact (fixedMassRealInverse_inner_im_zero m hm strength ε C U hReal (f i)).trans
        (Complex.ofReal_im (r i)).symm
  have hWeighted : (∑ i ∈ s, (w i : ℂ) * ⟪f i, R (f i)⟫_ℂ) =
      ((∑ i ∈ s, w i * r i : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hPair]
  have hSum : (∑ i ∈ s, w i * normalizedMatrix m strength ε hm R (f i) (f i)) =
      g⁻¹ * (∑ i ∈ s, w i * r i) - g⁻¹ * (∑ i ∈ s, w i * b i) := by
    calc
      _ = ∑ i ∈ s, (g⁻¹ * (w i * r i) - g⁻¹ * (w i * b i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [normalizedMatrix_eq]
        change w i * ((r i - b i) / g) = _
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  change Complex.exp (((1 * (W.evaluate h ω + ∑ i ∈ s,
    w i * normalizedMatrix m strength ε hm R (f i) (f i)) : ℝ) : ℂ) * Complex.I) =
      fixedMassResolventPhase m hm strength ε C 0 g s w f
        (U, W.evaluate h ω + originalResolventCentering m hm strength ε s w f)
  simp only [one_mul, hSum, fixedMassResolventPhase, fixedMassShiftedInverseVersion_zero,
    ← show R = fixedMassInverseVersion m hm strength ε C U from rfl, hWeighted]
  change Complex.exp _ = Complex.exp
    (((g⁻¹ : ℝ) : ℂ) * ((∑ i ∈ s, w i * r i : ℝ) : ℂ) * Complex.I +
      ((W.evaluate h ω + -(g⁻¹) * (∑ i ∈ s, w i * b i) : ℝ) : ℂ) * Complex.I)
  congr 1
  push_cast
  ring

/-- This is the original-boundary term of the phase comparison, with the
literal centered resolvent and physical mixed noise phase. -/
theorem tendsto_testedCharacteristic_original_boundary
    {Ω I : Type*} [MeasurableSpace Ω] (p : ProbabilityMeasure Ω)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m)
    (strength : ℝ) (hstrength : 0 < strength) (C : ℝ → ℝ)
    (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : RealTorusL2) :
    Tendsto (fun ε ↦
      ‖testedCharacteristic (p : Measure Ω) (fun ω ↦ W.evaluate h ω + ∑ i ∈ s,
          w i * normalizedMatrix m strength ε hm
            (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω)) (f i) (f i)) 1 -
        ∫ ω, fixedMassResolventPhase m hm strength ε (C ε)
          (((coupling strength ε ^ 2 : ℝ) : ℂ) * Complex.I)
          (coupling strength ε) s w f
          (φ.sample W ε ω, W.evaluate h ω + originalResolventCentering m hm strength ε s w f)
          ∂(p : Measure Ω)‖) cutoffFilter (𝓝 0) := by
  simp_rw [testedCharacteristic_normalizedMatrix_eq_originalResolventPhase W φ m hm strength]
  exact tendsto_actual_originalResolvent_boundary_g_sq p W φ m hm strength hstrength C s w f hw h
    (fun ε ↦ originalResolventCentering m hm strength ε s w f)

private theorem testedCharacteristic_sum_combine_noise
    {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (s : Finset I) (w : I → ℝ) (h : I → RealTorusL2) (Y : I → Ω → ℝ) :
    testedCharacteristic P (fun ω ↦ ∑ i ∈ s, w i * (W.evaluate (h i) ω + Y i ω)) 1 =
      testedCharacteristic P (fun ω ↦ W.evaluate (∑ i ∈ s, w i • h i) ω +
        ∑ i ∈ s, w i * Y i ω) 1 := by
  have hNoise := W.ae_evaluate_finset_smul s w h
  unfold testedCharacteristic
  refine integral_congr_ae (hNoise.mono fun ω hω ↦ ?_)
  have hSum : (∑ i ∈ s, w i * (W.evaluate (h i) ω + Y i ω)) =
      W.evaluate (∑ i ∈ s, w i • h i) ω + ∑ i ∈ s, w i * Y i ω := by
    rw [show (∑ i ∈ s, w i * (W.evaluate (h i) ω + Y i ω)) =
        ∑ i ∈ s, (w i * W.evaluate (h i) ω + w i * Y i ω) from
      Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _,
      Finset.sum_add_distrib]
    exact congrArg (fun x : ℝ ↦ x + ∑ i ∈ s, w i * Y i ω) hω
  exact congrArg (fun x : ℝ ↦ Complex.exp (((1 * x : ℝ) : ℂ) * Complex.I)) hSum

/-- The phase of the original canonical operator at the strictly
nonreal spectral shift used for comparison. -/
def canonicalOriginalComplexPhase
    {Ω : Type*} [MeasurableSpace Ω] (p : ProbabilityMeasure Ω)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ)
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℂ :=
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  let f (i : Fin n) := (M.probe i).test
  let g := coupling strength ε
  ∫ ω, fixedMassResolventPhase m hm strength ε (C ε) (((g ^ 2 : ℝ) : ℂ) * Complex.I)
    g Finset.univ t f (φ.sample W ε ω, W.evaluate (M.noiseDirection t) ω +
      originalResolventCentering m hm strength ε Finset.univ t f) ∂(p : Measure Ω)

/-- The original canonical real characteristic-function phase differs
from its nonreal counterpart by an error tending to zero. -/
theorem canonicalOriginalBoundary_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (p : ProbabilityMeasure Ω)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m) (strength : ℝ) (hstrength : 0 < strength)
    (C : ℝ → ℝ) {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (ht : ∀ j, 0 ≤ t j) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    Tendsto (fun ε ↦ ‖charFun (vectorLaw (M.originalLaw C ε) M.continuous_coordinate n : Measure _) t -
      canonicalOriginalComplexPhase p W W' hind φ m hm strength C t ε‖) cutoffFilter (𝓝 0) := by
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  let f (i : Fin n) := (M.probe i).test
  have hOriginal (ε : ℝ) : charFun (vectorLaw (M.originalLaw C ε) M.continuous_coordinate n : Measure _) t =
      testedCharacteristic (p : Measure Ω) (fun ω ↦ W.evaluate (M.noiseDirection t) ω +
        ∑ i : Fin n, t i * normalizedMatrix m strength ε hm
          (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω)) (f i) (f i)) 1 := by
    rw [M.original_phase C]
    exact testedCharacteristic_sum_combine_noise W Finset.univ t
      (fun i ↦ (M.probe i).noiseTest) _
  change Tendsto (fun ε ↦ ‖charFun (vectorLaw (M.originalLaw C ε) M.continuous_coordinate n :
    Measure _) t - canonicalOriginalComplexPhase p W W' hind φ m hm strength C t ε‖)
    cutoffFilter (𝓝 0)
  simp_rw [hOriginal]
  exact tendsto_testedCharacteristic_original_boundary p W φ m hm strength hstrength C
    Finset.univ t f (fun i _ ↦ ht i) (M.noiseDirection t)

/-- The diagonal original phase at σ = g² for the synthesized rapid
physical test, with deterministic free centering. -/
def canonicalOriginalDiagonalComplexPhase
    {Ω : Type*} [MeasurableSpace Ω] (p : ProbabilityMeasure Ω)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ)
    (f : UnitTorusRapidCoefficientSpace) (ε : ℝ) : ℂ :=
  let q := unitTorusRapidPhysicalProbe m hm f
  let g := coupling strength ε
  let s : Finset (Fin 1) := Finset.univ
  let w : Fin 1 → ℝ := fun _ ↦ 1
  let F : Fin 1 → UnitTorusL2 := fun _ ↦ q.test
  ∫ ω, fixedMassResolventPhase m hm strength ε (C ε) (((g ^ 2 : ℝ) : ℂ) * Complex.I)
    g s w F (φ.sample W ε ω, W.evaluate 0 ω +
      originalResolventCentering m hm strength ε s w F) ∂(p : Measure Ω)

/-- The original real-boundary error for each actual diagonal rapid test. -/
theorem canonicalOriginalDiagonalBoundary_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (p : ProbabilityMeasure Ω)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m) (strength : ℝ) (hstrength : 0 < strength)
    (C : ℝ → ℝ) (f : UnitTorusRapidCoefficientSpace) :
    let q := unitTorusRapidPhysicalProbe m hm f
    Tendsto (fun ε ↦
      ‖testedCharacteristic (p : Measure Ω) (fun ω ↦ normalizedMatrix m strength ε hm
        (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω)) q.test q.test) 1 -
        canonicalOriginalDiagonalComplexPhase p W φ m hm strength C f ε‖)
      cutoffFilter (𝓝 0) := by
  let q := unitTorusRapidPhysicalProbe m hm f
  let s : Finset (Fin 1) := Finset.univ
  let w : Fin 1 → ℝ := fun _ ↦ 1
  let F : Fin 1 → UnitTorusL2 := fun _ ↦ q.test
  have hZero : W.evaluate 0 =ᵐ[(p : Measure Ω)] fun _ ↦ 0 := by
    have h := W.ae_evaluate_finset_smul (∅ : Finset (Fin 1)) (fun _ ↦ 0) (fun _ ↦ 0)
    simpa only [Finset.sum_empty] using h.symm
  have hEq (ε : ℝ) :
      testedCharacteristic (p : Measure Ω) (fun ω ↦ W.evaluate 0 ω + ∑ i ∈ s,
        w i * normalizedMatrix m strength ε hm
          (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω)) (F i) (F i)) 1 =
      testedCharacteristic (p : Measure Ω) (fun ω ↦ normalizedMatrix m strength ε hm
        (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω)) q.test q.test) 1 := by
    unfold testedCharacteristic
    exact integral_congr_ae (hZero.mono fun ω hω ↦ by
      change W.evaluate 0 ω = 0 at hω
      simp only [s, w, F, hω, Fin.sum_univ_one, one_mul, zero_add])
  have h := tendsto_testedCharacteristic_original_boundary p W φ m hm strength hstrength C s w F
    (fun _ _ ↦ zero_le_one) 0
  simp_rw [hEq] at h
  exact h

end
end FixedMass
