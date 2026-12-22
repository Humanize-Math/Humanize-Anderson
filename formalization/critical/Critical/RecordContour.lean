import Critical.PhysicalStay
import Critical.RecordOriginal
import Critical.MaskedDamping

/-!
# First contact on an anisotropic record

Shift the standard Gaussian constant coordinate by iη/g. The field law
identifies the resulting two expectations with the real and damped
inverses on the original probability space. No inverse moment is used.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass Readout MeasureTheory ProbabilityTheory Filter Topology Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

namespace RecordContour
variable {Z : Type*} [MeasurableSpace Z] (d : Modes.Sample Z) (y : Z)

def resolvent (q : ℂ) : Operator :=
  d.resolver.R y * Ring.inverse
    (1 - ((d.resolver.shift y:ℂ)+q) • d.resolver.R y)

def Regular (q : ℂ) : Prop := ∀ j, (d.energy y j:ℂ) - q ≠ 0

theorem upper {q : ℂ} (hq : 0 < q.im) : Regular d y q := by
  intro j hj
  have he := congrArg Complex.im hj
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im] at he
  linarith

theorem real_ae {g : ℝ} (hg : 0 < g) (μ : Measure ℝ) [NoAtoms μ] :
    ∀ᵐ t : ℝ ∂μ, Regular d y ((g:ℂ)*(t:ℂ)) := by
  have hm := (Set.countable_range (fun j => d.energy y j / g)).measure_zero μ
  have ha : ∀ᵐ t : ℝ ∂μ, t ∉ Set.range (fun j => d.energy y j / g) := by
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using hm
  filter_upwards [ha] with t ht
  intro j hj
  rw [← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.ofReal_eq_zero] at hj
  exact ht ⟨j,(div_eq_iff hg.ne').mpr ((sub_eq_zero.mp hj).trans (mul_comm _ _))⟩

variable {d y} {q : ℂ}

theorem spec (hr : Regular d y q) :
    IsDomainInverse (RealAxis.damp (d.A y) q) (resolvent d y q) :=
  d.resolver.complex_spec y q (d.basis y) (d.energy y) (d.mem y) (d.eig y) hr

theorem analytic (hr : Regular d y q) : AnalyticAt ℂ (resolvent d y) q := by
  let B (z : ℂ) : Operator := 1 - ((d.resolver.shift y:ℂ)+z) • d.resolver.R y
  have hu : IsUnit (B q) := by
    by_contra hn
    have h := (spec hr).inverse_apply ⟨d.basis y 0,d.mem y 0⟩
    change (d.resolver.R y * Ring.inverse (B q)) _ = d.basis y 0 at h
    rw [Ring.inverse_non_unit _ hn,mul_zero,ContinuousLinearMap.zero_apply] at h
    exact (d.basis y).orthonormal.ne_zero 0 h.symm
  have hb : AnalyticAt ℂ B q :=
    analyticAt_const.sub ((analyticAt_const.add analyticAt_id).fun_smul analyticAt_const)
  have hi : AnalyticAt ℂ Ring.inverse (B q) := by
    rw [← hu.unit_spec]
    exact analyticAt_inverse hu.unit
  exact analyticAt_const.mul (hi.comp (f := B) hb)

theorem inner_im {R : Operator} (hi : IsDomainInverse (RealAxis.damp (d.A y) q) R)
    (f : UnitTorusL2) :
    (⟪f,R f⟫_ℂ).im = q.im * ‖R f‖^2 := by
  let u : UnitTorusDomain := ⟨R f,hi.inDomain f⟩
  have he : d.A y u - q • R f = f := hi.apply_inverse f
  have hr : (⟪d.A y u,R f⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp
    ((inner_conj_symm (𝕜 := ℂ) (R f) (d.A y u)).trans (d.symmetric y u u).symm)
  calc
    _ = (⟪d.A y u - q • R f,R f⟫_ℂ).im := congrArg
      (fun x : UnitTorusL2 => (⟪x,R f⟫_ℂ).im) he.symm
    _ = _ := by
      rw [inner_sub_left,inner_smul_left,(inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (R f)).trans
        (Complex.ofReal_pow _ _).symm]
      simp [Complex.sub_im,Complex.mul_im,hr,← Complex.ofReal_pow]

private def h (z : ℂ) := (1 - Complex.I*z)⁻¹

private theorem lower {z : ℂ} (hz : 0 ≤ z.im) : 1 ≤ ‖1 - Complex.I*z‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp [Complex.mul_re,hz]

private theorem bounded {z : ℂ} (hz : 0 ≤ z.im) : ‖h z‖ ≤ 1 := by
  rw [h,norm_inv]
  exact inv_le_one_of_one_le₀ (lower hz)

private def test (d : Modes.Sample Z) (y : Z) (f : UnitTorusL2) (g : ℝ) (z : ℂ) :=
  h ⟪f,resolvent d y ((g:ℂ)*z) f⟫_ℂ

private theorem differentiable {g : ℝ} (f : UnitTorusL2) {z : ℂ}
    (hr : Regular d y ((g:ℂ)*z)) (hz : 0 ≤ ((g:ℂ)*z).im) :
    DifferentiableAt ℂ (test d y f g) z := by
  let L : Operator →L[ℂ] ℂ := (innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 f)
  have he : DifferentiableAt ℂ (fun w => ⟪f,resolvent d y ((g:ℂ)*w) f⟫_ℂ) z :=
    (L.differentiableAt.comp _ (analytic hr).differentiableAt).comp z
      (differentiableAt_id.const_mul _)
  have hp : 0 ≤ (⟪f,resolvent d y ((g:ℂ)*z) f⟫_ℂ).im := by
    rw [inner_im (spec hr)]
    exact mul_nonneg hz (sq_nonneg _)
  exact ((differentiableAt_const _).sub (he.const_mul Complex.I)).inv
    (norm_pos_iff.mp (zero_lt_one.trans_le (lower hp)))

private theorem vertical (d : Modes.Sample Z) (y : Z) (f : UnitTorusL2) {g η : ℝ}
    (hg : 0 < g) (hη : 0 < η) :
    ‖(∫ t : ℝ, test d y f g ((t:ℂ)+((η/g:ℝ):ℂ)*Complex.I) ∂gaussianReal 0 1) -
      ∫ t : ℝ, test d y f g t ∂gaussianReal 0 1‖ ≤ η/g * boundaryGaussianFirstAbs := by
  let F := test d y f g
  have hz (z : ℂ) (h : 0 < z.im) : 0 < ((g:ℂ)*z).im := by
    simpa [Complex.mul_im] using mul_pos hg h
  have ha : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := fun z h =>
    (differentiable f (upper d y (hz z h)) (hz z h).le).differentiableWithinAt
  have hb (z : ℂ) (h : 0 < z.im) : ‖F z‖ ≤ 1 := by
    apply bounded
    rw [inner_im (spec (upper d y (hz z h)))]
    exact mul_nonneg (hz z h).le (sq_nonneg _)
  have ht : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      Tendsto (fun u : ℝ => F ((t:ℂ)+(u:ℂ)*Complex.I)) (𝓝[>] 0) (𝓝 (F t)) := by
    filter_upwards [real_ae d y hg volume] with t h
    have hc : ContinuousAt F (t:ℂ) := (differentiable f h (by simp)).continuousAt
    have hL : Continuous (fun u : ℝ => (t:ℂ)+(u:ℂ)*Complex.I) := by fun_prop
    have h₀ : Tendsto (fun u : ℝ => (t:ℂ)+(u:ℂ)*Complex.I) (𝓝[>] 0) (𝓝 (t:ℂ)) := by
      simpa using (hL.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    exact hc.tendsto.comp h₀
  simpa only [zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,abs_zero,add_zero,F]
    using norm_gaussian_verticalShift_sub_le F 0 ha hb ht (div_pos hη hg)

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {N L : ℝ} (p : Record.Point N L) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem direct {U : FieldSample} (hu : ∀ x, (U x).im = 0) : p.direct.A U = p.operator U := by
  simpa only [shifted,zero_mul,Complex.ofReal_zero,zero_smul,sub_zero] using p.direct_eq hu

private theorem split (ω : Ω) (t : ℝ) :
    p.direct.A (Resampling.field φ W p.i (ω,t)) =
      RealAxis.damp ((p.sample φ W).A ω) ((p.g:ℂ)*(t:ℂ)) := by
  rw [direct p (fun x => by simp [Resampling.field,residual,φ.sample_real W p.i.ε ω x])]
  have he : p.operator (Resampling.field φ W p.i (ω,t)) =
      shifted (p.sample φ W).A p.g (ω,t) := by
    ext u : 1
    rw [p.operator_apply,p.physical]
    rfl
  rw [he,shifted,Complex.ofReal_mul]
  rfl

def entry (η : ℝ) (f : UnitTorusL2) (U : FieldSample) := ⟪f,p.direct.atDamping η U f⟫_ℂ

theorem entry_measurable (η : ℝ) (f : UnitTorusL2) : Measurable (entry p η f) :=
  (show Continuous (fun A : Operator => ⟪f,A f⟫_ℂ) by fun_prop).measurable.comp
    (p.direct.atDamping_measurable η)

theorem entry_im (η : ℝ) (hη : 0 < η) (f : UnitTorusL2) (U : FieldSample) :
    (entry p η f U).im = η*‖p.direct.atDamping η U f‖^2 := by
  simpa [entry] using inner_im (p.direct.atDamping_spec η hη U) f

private theorem conditional (f : UnitTorusL2) {η : ℝ} (hη : 0 < η) (ω : Ω) :
    ‖(∫ t : ℝ, h (entry p η f (Resampling.field φ W p.i (ω,t))) ∂gaussianReal 0 1) -
      ∫ t : ℝ, h (realEntry p.directInverse f (Resampling.field φ W p.i (ω,t))) ∂gaussianReal 0 1‖ ≤
      η/p.g*boundaryGaussianFirstAbs := by
  let d := p.sample φ W
  let F := test d ω f p.g
  let U (t : ℝ) := Resampling.field φ W p.i (ω,t)
  have hg : 0 < p.g := div_pos p.i.coupling_pos (Real.sqrt_pos.mpr p.i.length_pos)
  letI : NoAtoms (gaussianReal 0 1) := by
    rw [← uvNormalMeasure_eq_gaussian]
    exact normalMeasure_noAtoms
  have h₀ : ∀ᵐ t : ℝ ∂gaussianReal 0 1,
      F t = h (realEntry p.directInverse f (U t)) := by
    filter_upwards [real_ae d ω hg (gaussianReal 0 1)] with t ht
    have hr := spec ht
    have hi : IsDomainInverse (shifted p.direct.A 0 (U t,0))
        (resolvent d ω ((p.g:ℂ)*(t:ℂ))) := by
      simp only [shifted,zero_mul,Complex.ofReal_zero,zero_smul,sub_zero,U,split]
      exact hr
    have he : p.directInverse (U t) = resolvent d ω ((p.g:ℂ)*(t:ℂ)) :=
      (p.direct.resolver.inverse_of_exists hi).unique hi
    have hm : (⟪f,resolvent d ω ((p.g:ℂ)*(t:ℂ)) f⟫_ℂ).im = 0 := by
      rw [inner_im hr]
      simp
    rw [realEntry,he]
    exact congrArg h (Complex.ext rfl (hm.trans (Complex.ofReal_im _).symm))
  have h₁ (t : ℝ) : F ((t:ℂ)+((η/p.g:ℝ):ℂ)*Complex.I) = h (entry p η f (U t)) := by
    let z := (p.g:ℂ)*((t:ℂ)+((η/p.g:ℝ):ℂ)*Complex.I)
    have he : z = (p.g:ℂ)*(t:ℂ) + Complex.I*(η:ℂ) := by
      unfold z
      rw [mul_add,← mul_assoc,← Complex.ofReal_mul p.g (η/p.g),mul_div_cancel₀ _ hg.ne',
        mul_comm (η:ℂ)]
    have hz : 0 < z.im := by rw [he]; simpa using hη
    have hr := spec (upper d ω hz)
    have ha : RealAxis.damp (d.A ω) z =
        RealAxis.damp (p.direct.A (U t)) (Complex.I*(η:ℂ)) := by
      rw [he,show p.direct.A (U t) = _ from split p φ W ω t,RealAxis.damp,
        RealAxis.damp,RealAxis.damp,add_smul,sub_add_eq_sub_sub]
    rw [ha] at hr
    exact congrArg (fun A : Operator => h ⟪f,A f⟫_ℂ)
      (hr.unique (p.direct.atDamping_spec η hη (U t)))
  have hc := vertical d ω f hg hη
  change ‖(∫ t : ℝ, F ((t:ℂ)+((η/p.g:ℝ):ℂ)*Complex.I) ∂gaussianReal 0 1) -
      ∫ t : ℝ, F t ∂gaussianReal 0 1‖ ≤ _ at hc
  rw [integral_congr_ae h₀,integral_congr_ae (.of_forall h₁)] at hc
  exact hc

private theorem transfer (F : FieldSample → ℂ) (hm : Measurable F)
    (hp : ∀ U, 0 ≤ (F U).im) :
    Integrable (fun ω => h (F (φ.sample W p.i.ε ω))) (P : Measure Ω) ∧
    Integrable (fun x => h (F (Resampling.field φ W p.i x))) (normalProduct P : Measure (Ω × ℝ)) ∧
    (∫ ω, h (F (φ.sample W p.i.ε ω)) ∂(P : Measure Ω)) =
      ∫ x, h (F (Resampling.field φ W p.i x)) ∂(normalProduct P : Measure (Ω × ℝ)) := by
  have hm' : Measurable (fun U => h (F U)) :=
    (measurable_const.sub (measurable_const.mul hm)).inv
  have hm₀ := φ.measurable_sample W p.i.ε
  have hm₁ := Resampling.field_measurable φ W p.i
  refine ⟨(integrable_const (1:ℝ)).mono' (hm'.comp hm₀).aestronglyMeasurable
      (.of_forall fun _ => bounded (hp _)),
    (integrable_const (1:ℝ)).mono' (hm'.comp hm₁).aestronglyMeasurable
      (.of_forall fun _ => bounded (hp _)),?_⟩
  rw [← integral_map hm₀.aemeasurable (hm'.aestronglyMeasurable
    (μ := (P : Measure Ω).map (φ.sample W p.i.ε))),← Resampling.field_law φ W p.i]
  exact integral_map hm₁.aemeasurable hm'.aestronglyMeasurable

def original (ω : Ω) : Operator := p.directInverse (φ.sample W p.i.ε ω)
def lifted (η : ℝ) (f : UnitTorusL2) (ω : Ω) := entry p η f (φ.sample W p.i.ε ω)

theorem compare (f : UnitTorusL2) {η : ℝ} (hη : 0 < η) :
    |M P (realEntry (original p φ W) f) - M P (lifted p φ W η f)| ≤
      η/p.g*boundaryGaussianFirstAbs := by
  let A := realEntry p.directInverse f
  let B := entry p η f
  have hm : Measurable A := (show Continuous (fun T : Operator =>
    ((⟪f,T f⟫_ℂ).re:ℂ)) by fun_prop).measurable.comp p.directInverse_measurable
  obtain ⟨iA,jA,eA⟩ := transfer p φ W A hm (fun _ => le_of_eq (Complex.ofReal_im _).symm)
  obtain ⟨iB,jB,eB⟩ := transfer p φ W B (entry_measurable _ _ _) (fun U => by
    rw [show (B U).im = _ from entry_im p η hη f U]
    exact mul_nonneg hη.le (sq_nonneg _))
  have hc : ‖(∫ ω, h (B (φ.sample W p.i.ε ω)) ∂(P : Measure Ω)) -
      ∫ ω, h (A (φ.sample W p.i.ε ω)) ∂(P : Measure Ω)‖ ≤ η/p.g*boundaryGaussianFirstAbs := by
    rw [eB,eA]
    rw [show (normalProduct P : Measure (Ω × ℝ)) =
      (P : Measure Ω).prod (gaussianReal 0 1) from rfl] at jA jB ⊢
    rw [integral_prod (μ := (P : Measure Ω)) (ν := gaussianReal 0 1)
      (fun x => h (B (Resampling.field φ W p.i x))) jB,
      integral_prod (μ := (P : Measure Ω)) (ν := gaussianReal 0 1)
      (fun x => h (A (Resampling.field φ W p.i x))) jA,
      ← integral_sub jB.integral_prod_left jA.integral_prod_left]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (jB.integral_prod_left.sub jA.integral_prod_left).norm
      (integrable_const (η/p.g*boundaryGaussianFirstAbs)) (conditional p φ W f hη)).trans_eq ?_
    simp
  have hh := (Complex.abs_re_le_norm _).trans hc
  have hr (U : Ω → ℂ) (iU : Integrable U (P : Measure Ω)) :
      (∫ ω, U ω ∂(P : Measure Ω)).re = ∫ ω, (U ω).re ∂(P : Measure Ω) :=
    (integral_re iU).symm
  rw [Complex.sub_re,hr _ iB,hr _ iA,abs_sub_comm] at hh
  exact hh

def residualAt (ω : ℝ) (u : UnitTorusDomain) (y : Ω) : UnitTorusL2 :=
  p.operator (φ.sample W p.i.ε y) u - (ω:ℂ) • (u:UnitTorusL2)

theorem data {ω G η : ℝ} (hη : 0 < η) (hg : 2*G ≤ |ω|)
    (f : UnitTorusL2) (u : UnitTorusDomain) (x : Ω) :
    ResidualData 1 η G f (lifted p φ W η f x)
      (‖f - (u:UnitTorusL2)‖^2) (‖residualAt p φ W ω u x‖^2) := by
  let U := φ.sample W p.i.ε x
  let R := p.direct.atDamping η U
  have hr := p.direct.atDamping_spec η hη U
  have hX : p.direct.A U ⟨R f,hr.inDomain f⟩ - (Complex.I*(η:ℂ)) • R f = f :=
    hr.apply_inverse f
  left
  refine ⟨ω,R f,(u : UnitTorusL2),residualAt p φ W ω u x,
    hg,rfl,entry_im p η hη f U,le_rfl,le_rfl,?_⟩
  have hs : ⟪p.direct.A U ⟨R f,hr.inDomain f⟩,(u:UnitTorusL2)⟫_ℂ =
      ⟪R f,p.direct.A U u⟫_ℂ := p.direct.symmetric U ⟨R f,hr.inDomain f⟩ u
  rw [sub_eq_iff_eq_add.mp hX,inner_add_left,inner_smul_left,map_mul,
    Complex.conj_ofReal,Complex.conj_I] at hs
  rw [residualAt,← direct p (φ.sample_real W p.i.ε x),inner_sub_right,inner_smul_right,
    ← hs,one_mul,Complex.ofReal_one]
  ring

end RecordContour

open RecordContour
universe w
variable {Ω : Type w} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {N L : ℝ} (p : Record.Point N L) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

/-- A corrector on the original sample, with the recorded kinetic matrix,
coupling and mass. Its two square errors are the only moment inputs. -/
def RecordResidual (f : UnitTorusL2) (δ : ℝ) : Prop :=
  ∃ (η ω G C₁ C₂ : ℝ) (u : Ω → UnitTorusDomain),
    0 < η ∧ 0 < G ∧ 2*G ≤ |ω| ∧
    (Integrable (fun y => ‖f - (u y : UnitTorusL2)‖^2) (P : Measure Ω) ∧
      (∫ y, ‖f - (u y : UnitTorusL2)‖^2 ∂(P : Measure Ω)) ≤ C₁) ∧
    (Integrable (fun y => ‖residualAt p φ W ω (u y) y‖^2) (P : Measure Ω) ∧
      (∫ y, ‖residualAt p φ W ω (u y) y‖^2 ∂(P : Measure Ω)) ≤ C₂) ∧
    η / p.g * boundaryGaussianFirstAbs + ((2*C₁ + 2*C₂/G^2)/η + 1/G*‖f‖^2) < δ

variable {p φ W} {f : UnitTorusL2} {δ : ℝ}
theorem RecordResidual.exit (h : RecordResidual p φ W f δ) :
    ResidualExit P (RecordContour.original p φ W) f δ := by
  obtain ⟨η,ω,G,C₁,C₂,u,hη,hG,hg,hE,hD,hc⟩ := h
  refine ⟨1,η,G,lifted p φ W η f,∅,fun y => ‖f - (u y : UnitTorusL2)‖^2,
    fun y => ‖residualAt p φ W ω (u y) y‖^2,zero_lt_one,hη,hG,MeasurableSet.empty,
    ((entry_measurable p η f).comp (φ.measurable_sample W p.i.ε)).aemeasurable,
    hE.1.integrableOn,hD.1.integrableOn,?_,?_⟩
  · exact ae_of_all _ fun y =>
      ⟨fun h => False.elim h,fun _ => RecordContour.data p φ W hη hg f (u y) y⟩
  · rw [Set.compl_empty,setIntegral_univ,setIntegral_univ,measureReal_empty,add_zero]
    refine lt_of_le_of_lt (add_le_add (RecordContour.compare p φ W f hη) ?_) hc
    gcongr
    · exact hE.2
    · exact hD.2

theorem RecordResidual.sampled (h : RecordResidual p φ W f δ) :
    SampledExit.{w} (p.law φ W) f δ :=
  ⟨Ω,inferInstance,P,RecordContour.original p φ W,(p.original_measurable φ W).aemeasurable,
    p.original_law φ W,h.exit⟩

end Critical.Trajectory.FirstContact
