import FixedMass.RareOriginPhysicalNoise

/-! The exact finite Gaussian Laplace transform for rational tests of
the actual bounded-zoom microscopic noise. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def rareOriginNoiseValue (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength ε r : ℝ) (x : Coordinates 4) (ω : Ω) : ℝ :=
  coupling strength ε*(r^2*(φ.sample W ε ω (torusProjection4 1 (r • x))).re)

theorem rareOrigin_gaussian_norm_and_evaluation
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {r ε : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hε : 0 < ε) [Fact (0 < (1 : ℝ)/r)]
    {I : Type*} [Fintype I] (x : I → Coordinates 4) (q : I → ℝ)
    (hx : ∀ i, ‖x i‖+(ε/r)*φ.radius < ((1 : ℝ)/r)/2) (strength : ℝ) :
    ∃ f : RealTorusL2, ‖f‖ = ‖∑ i, q i • rareOriginNoiseTest φ (div_pos hε hr) (x i)‖ ∧
      (fun ω => ∑ i, q i * rareOriginNoiseValue φ W strength ε r (x i) ω) =ᵐ[P]
        fun ω => coupling strength ε * W.evaluate f ω := by
  let l := (1 : ℝ)/r
  let z (i : I) := torusUVDilation 1 r (torusProjection4 l (x i))
  let T (i : I) := microscopicNoiseTest hε φ.radius_nonneg φ.smooth.continuous.measurable
    φ.support φ.bounded (z i)
  let f₀ (i : I) := rareOriginNoiseTest φ (div_pos hε hr) (x i)
  let D := uvDilationNoiseL2Embedding (L := 1) hr
  let E := centeredTorusL2Embedding l
  let R (i : I) := rareCenteredTorusRestriction l (f₀ i)
  have hD (i : I) : D (R i) = r^2 • T i := rareOrigin_physical_noise_test φ hr hr₁ hε (x i) (hx i)
  have hE (i : I) : E (R i) = f₀ i := by
    apply centeredTorusL2Embedding_restriction_eq_of_support
    filter_upwards [rareOriginNoiseTest_coe φ (div_pos hε hr) (x i)] with y hy hy₀
    have h := congrFun (centered_mollifier_test_pointwise (L := l)
      (realMollifierDilation4 (ε/r) φ.φ)
      (realMollifierDilation4_support (div_pos hε hr) φ.support) (x i) (hx i)) y
    rw [indicator_of_not_mem hy₀] at h
    exact hy.trans h.symm
  let f := ∑ i, (q i*r^2) • T i
  refine ⟨f,?_,?_⟩
  · have hF : D (∑ i, q i • R i) = f := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,hD,smul_smul]
    rw [← hF,D.norm_map,← E.norm_map (∑ i, q i • R i),map_sum]
    simp only [map_smul,hE]
    rfl
  · have hSample (i : I) : ∀ᵐ ω ∂P,
        (φ.sample W ε ω (torusProjection4 1 (r • x i))).re = W.evaluate (T i) ω := by
      have h := φ.sample_ae W hε (z i)
      have hz : z i = torusProjection4 1 (r • x i) := torusUVDilation_apply_projection hr (x i)
      exact h.mono fun ω hω => by
        change φ.sample W ε ω (z i) = (W.evaluate (T i) ω : ℂ) at hω
        rw [← hz,hω,Complex.ofReal_re]
    filter_upwards [eventually_all.2 hSample,W.ae_evaluate_finset_smul Finset.univ
      (fun i => q i*r^2) T] with ω hω hEval
    change (∑ i,q i*rareOriginNoiseValue φ W strength ε r (x i) ω) =
      coupling strength ε*W.evaluate f ω
    rw [show W.evaluate f ω = ∑ i,(q i*r^2)*W.evaluate (T i) ω from hEval.symm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [rareOriginNoiseValue,hω]
    ring

theorem rareOrigin_gaussian_log_mgf
    [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {r ε : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hε : 0 < ε) (hε₁ : ε < 1) [Fact (0 < (1 : ℝ)/r)]
    {I : Type*} [Fintype I] (x : I → Coordinates 4) (q : I → ℝ)
    (hx : ∀ i, ‖x i‖+(ε/r)*φ.radius < ((1 : ℝ)/r)/2) (strength θ : ℝ) :
    Real.log (∫ ω, Real.exp (θ*logCutoff ε*
        (∑ i, q i*rareOriginNoiseValue φ W strength ε r (x i) ω)) ∂P) / logCutoff ε =
      θ^2/2*strength^2*‖∑ i, q i • rareOriginNoiseTest φ (div_pos hε hr) (x i)‖^(2 : ℕ) := by
  obtain ⟨f,hNorm,hEval⟩ := rareOrigin_gaussian_norm_and_evaluation φ W hr hr₁ hε x q hx strength
  rw [show (∫ ω, Real.exp (θ*logCutoff ε*
        (∑ i, q i*rareOriginNoiseValue φ W strength ε r (x i) ω)) ∂P) =
      ∫ ω, Real.exp (θ*logCutoff ε*(coupling strength ε*W.evaluate f ω)) ∂P from
      integral_congr_ae (hEval.mono fun _ hω => congrArg (fun y => Real.exp (θ*logCutoff ε*y)) hω)]
  have hL := logCutoff_pos hε hε₁
  have h := normalized_whiteNoise_eval_log_mgf W f hL zero_lt_one θ (coupling strength ε)
  simp only [one_pow,mul_one] at h
  rw [h,hNorm]
  have hG : logCutoff ε * coupling strength ε ^ 2 = strength ^ 2 := by
    rw [coupling,div_pow,Real.sq_sqrt hL.le]
    field_simp [hL.ne']
  rw [hG]

theorem rareOrigin_gaussian_integrable_exp
    [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) {I : Type*} [Fintype I] (x : I → Coordinates 4) (q : I → ℝ)
    (strength r b : ℝ) :
    Integrable (fun ω => Real.exp (b*∑ i,q i*rareOriginNoiseValue φ W strength ε r (x i) ω)) P := by
  let z (i : I) := torusProjection4 1 (r • x i)
  let T (i : I) := microscopicNoiseTest hε φ.radius_nonneg φ.smooth.continuous.measurable
    φ.support φ.bounded (z i)
  let f := ∑ i, q i • T i
  have hSample (i : I) : ∀ᵐ ω ∂P, (φ.sample W ε ω (z i)).re = W.evaluate (T i) ω :=
    (φ.sample_ae W hε (z i)).mono fun _ h => congrArg Complex.re h
  have hAe : (fun ω => Real.exp ((b*coupling strength ε*r^2)*W.evaluate f ω)) =ᵐ[P]
      fun ω => Real.exp (b*∑ i,q i*rareOriginNoiseValue φ W strength ε r (x i) ω) := by
    filter_upwards [eventually_all.2 hSample,W.ae_evaluate_finset_smul Finset.univ q T] with ω hω hEval
    apply congrArg Real.exp
    rw [show W.evaluate f ω = ∑ i, q i*W.evaluate (T i) ω from hEval.symm]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [rareOriginNoiseValue,show torusProjection4 1 (r • x i) = z i from rfl,hω]
    ring
  refine (show Integrable (fun ω => Real.exp ((b*coupling strength ε*r^2)*W.evaluate f ω)) P by
    by_contra hn
    have h := mgf_gaussianReal (X := W.evaluate f) (p := P) (whiteNoise_eval_gaussianLaw W f)
      (b*coupling strength ε*r^2)
    rw [mgf,integral_undef hn] at h
    exact (Real.exp_pos _).ne' h.symm).congr hAe

theorem rareOrigin_gaussian_mgf
    [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {r ε : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hε : 0 < ε) (hε₁ : ε < 1) [Fact (0 < (1 : ℝ)/r)]
    {I : Type*} [Fintype I] (x : I → Coordinates 4) (q : I → ℝ)
    (hx : ∀ i, ‖x i‖+(ε/r)*φ.radius < ((1 : ℝ)/r)/2) (strength θ : ℝ) :
    mgf (fun ω => ∑ i, q i*rareOriginNoiseValue φ W strength ε r (x i) ω) P (θ*logCutoff ε) =
      Real.exp ((θ^2*(strength^2*‖∑ i, q i • rareOriginNoiseTest φ (div_pos hε hr) (x i)‖^(2 : ℕ))/2)*
        logCutoff ε) := by
  let X (ω : Ω) := ∑ i, q i*rareOriginNoiseValue φ W strength ε r (x i) ω
  let t := θ*logCutoff ε
  have h := rareOrigin_gaussian_log_mgf φ W hr hr₁ hε hε₁ x q hx strength θ
  have hExpect : 0 < mgf X P t := by
    unfold mgf
    exact integral_exp_pos (rareOrigin_gaussian_integrable_exp φ W hε x q strength r t)
  have hL := logCutoff_pos hε hε₁
  have hEq := (div_eq_iff hL.ne').mp h
  change Real.log (mgf X P t) = _ at hEq
  change mgf X P t = _
  rw [← Real.exp_log hExpect,hEq]
  congr 1
  ring

end FixedMass
