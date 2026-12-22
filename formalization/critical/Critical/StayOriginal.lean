import Critical.StayContour
import Critical.StayTransfer

/-! The unmasked physical law at the double damping, for arbitrary mass
and arbitrary tensor in the physical chart. The estimates hold before
a clipping set or a stopping radius has been chosen. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Readout RealAxis RecordContour Modes ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 130000

variable {Ω : Type*} [MeasurableSpace Ω]

def two (b : Modes.Sample Ω) (D : Op) (η σ : ℝ) (x : Ω) :=
  resolved (dual (b.A x) D η σ)

def twoEntry (b : Modes.Sample Ω) (D : Op) (η σ : ℝ) (f : UnitTorusL2) (x : Ω) :=
  ⟪f,two b D η σ x f⟫_ℂ

variable (b : Modes.Sample Ω) {D : Op} {η σ : ℝ}
  (hp : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ) (hη : 0 ≤ η) (hσ : 0 < σ)

include hp hη hσ

theorem two_inverse (x : Ω) : IsDomainInverse (dual (b.A x) D η σ) (two b D η σ x) := by
  have he : ∀ T : RealAxis.Hamiltonian, damp T 0 = T := by intro T; simp [damp]
  have hi := line_inverse b x hp hη (q := 0) (by simpa using hσ : 0 < σ + (0:ℂ).im)
  rwa [lineOp,he] at hi

theorem two_measurable (f : UnitTorusL2) :
    Measurable (twoEntry b D η σ f) :=
  (show Continuous (fun v : UnitTorusL2 => ⟪f,v⟫_ℂ) by fun_prop).measurable.comp
    ((dual_measurable b D η σ (two_inverse b hp hη hσ)).apply_continuousLinearMap f)

theorem two_nonneg (f : UnitTorusL2) (x : Ω) : 0 ≤ (twoEntry b D η σ f x).im := by
  have hr (u : UnitTorusDomain) : (⟪b.A x u,(u:UnitTorusL2)⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp ((inner_conj_symm (𝕜 := ℂ) (u:UnitTorusL2)
      (b.A x u)).trans (b.symmetric x u u).symm)
  rw [twoEntry,dual_im (two_inverse b hp hη hσ x) hr hp]
  positivity

omit hp hη hσ
namespace Original
variable {P : ProbabilityMeasure Ω} {N L : ℝ} (p : Record.Point N L) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem field_eq (ω : Ω) (t : ℝ) :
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


variable (hc : ∀ u, ‖D u‖ ≤ ‖u‖)

include hp hη hσ hc in
private theorem conditional (f : UnitTorusL2) (ω : Ω) :
    ‖(∫ t : ℝ, hol (realEntry p.directInverse f (Resampling.field φ W p.i (ω,t))) ∂gaussianReal 0 1) -
      ∫ t : ℝ, hol (twoEntry p.direct D η σ f (Resampling.field φ W p.i (ω,t))) ∂gaussianReal 0 1‖ ≤
      Real.exp (1/2)*((η+σ)/p.g) := by
  let d := p.sample φ W
  let F := testAt (resolvent d ω) f p.g
  let U (t : ℝ) := Resampling.field φ W p.i (ω,t)
  have hg : 0 < p.g := div_pos p.i.coupling_pos (Real.sqrt_pos.mpr p.i.length_pos)
  letI : NoAtoms (gaussianReal 0 1) := by
    rw [← uvNormalMeasure_eq_gaussian]
    exact normalMeasure_noAtoms
  have h₀ : ∀ᵐ t : ℝ ∂gaussianReal 0 1,
      F t = hol (realEntry p.directInverse f (U t)) := by
    filter_upwards [real_ae d ω hg (gaussianReal 0 1)] with t ht
    have hr := spec ht
    have hi : IsDomainInverse (shifted p.direct.A 0 (U t,0))
        (resolvent d ω ((p.g:ℂ)*(t:ℂ))) := by
      simp only [shifted,zero_mul,Complex.ofReal_zero,zero_smul,sub_zero,U,field_eq]
      exact hr
    have he : p.directInverse (U t) = resolvent d ω ((p.g:ℂ)*(t:ℂ)) :=
      (p.direct.resolver.inverse_of_exists hi).unique hi
    have hm : (⟪f,resolvent d ω ((p.g:ℂ)*(t:ℂ)) f⟫_ℂ).im = 0 := by
      rw [inner_im hr]
      simp
    rw [realEntry,he]
    exact congrArg hol (Complex.ext rfl (hm.trans (Complex.ofReal_im _).symm))
  have h₁ (t : ℝ) : testAt (lineOp d ω D η σ) f p.g (t:ℂ) =
      hol (twoEntry p.direct D η σ f (U t)) := by
    let q := (p.g:ℂ)*(t:ℂ)
    have hi := line_inverse d ω hp hη (q := q) (by simpa [q] using hσ : 0 < σ + q.im)
    have he : damp (dual (d.A ω) D η σ) q = dual (p.direct.A (U t)) D η σ := by
      rw [show p.direct.A (U t) = _ from field_eq p φ W ω t]
      apply LinearMap.ext
      intro u
      change d.A ω u - (Complex.I*(η:ℂ)) • D (D u) - (Complex.I*(σ:ℂ)) • (u:UnitTorusL2)
        - q • (u:UnitTorusL2) = d.A ω u - q • (u:UnitTorusL2) -
        (Complex.I*(η:ℂ)) • D (D u) - (Complex.I*(σ:ℂ)) • (u:UnitTorusL2)
      abel
    rw [he] at hi
    exact congrArg (fun A : Op => hol ⟪f,A f⟫_ℂ)
      (hi.unique (two_inverse p.direct hp hη hσ (U t)))
  have hh := dual_contour d ω f hg hη hσ hp hc
  change ‖(∫ t : ℝ, F (t:ℂ) ∂gaussianReal 0 1) - _‖ ≤ _ at hh
  rw [integral_congr_ae h₀,integral_congr_ae (.of_forall h₁)] at hh
  exact hh

private theorem transfer (F : FieldSample → ℂ) (hm : Measurable F)
    (hp : ∀ U, 0 ≤ (F U).im) :
    Integrable (fun ω => hol (F (φ.sample W p.i.ε ω))) (P : Measure Ω) ∧
    Integrable (fun x => hol (F (Resampling.field φ W p.i x))) (normalProduct P : Measure (Ω × ℝ)) ∧
    (∫ ω, hol (F (φ.sample W p.i.ε ω)) ∂(P : Measure Ω)) =
      ∫ x, hol (F (Resampling.field φ W p.i x)) ∂(normalProduct P : Measure (Ω × ℝ)) := by
  have hm' : Measurable (fun U => hol (F U)) :=
    (measurable_const.sub (measurable_const.mul hm)).inv
  have hm₀ := φ.measurable_sample W p.i.ε
  have hm₁ := Resampling.field_measurable φ W p.i
  refine ⟨(integrable_const (1:ℝ)).mono' (hm'.comp hm₀).aestronglyMeasurable
      (.of_forall fun _ => hol_norm (hp _)),
    (integrable_const (1:ℝ)).mono' (hm'.comp hm₁).aestronglyMeasurable
      (.of_forall fun _ => hol_norm (hp _)),?_⟩
  rw [← integral_map hm₀.aemeasurable (hm'.aestronglyMeasurable
    (μ := (P : Measure Ω).map (φ.sample W p.i.ε))),← Resampling.field_law φ W p.i]
  exact integral_map hm₁.aemeasurable hm'.aestronglyMeasurable

def lifted (D : Op) (η σ : ℝ) (f : UnitTorusL2) (x : Ω) :=
  twoEntry p.direct D η σ f (φ.sample W p.i.ε x)

include hp hη hσ hc in
theorem compare (f : UnitTorusL2) :
    |M P (realEntry (original p φ W) f) - M P (lifted p φ W D η σ f)| ≤
      Real.exp (1/2)*((η+σ)/p.g) := by
  let A := realEntry p.directInverse f
  let B := twoEntry p.direct D η σ f
  have hm : Measurable A := (show Continuous (fun T : Operator =>
    ((⟪f,T f⟫_ℂ).re:ℂ)) by fun_prop).measurable.comp p.directInverse_measurable
  obtain ⟨iA,jA,eA⟩ := transfer p φ W A hm (fun _ => le_of_eq (Complex.ofReal_im _).symm)
  obtain ⟨iB,jB,eB⟩ := transfer p φ W B (two_measurable _ hp hη hσ f) (two_nonneg _ hp hη hσ f)
  have he : ‖(∫ ω, hol (A (φ.sample W p.i.ε ω)) ∂(P : Measure Ω)) -
      ∫ ω, hol (B (φ.sample W p.i.ε ω)) ∂(P : Measure Ω)‖ ≤ Real.exp (1/2)*((η+σ)/p.g) := by
    rw [eA,eB]
    rw [show (normalProduct P : Measure (Ω × ℝ)) =
      (P : Measure Ω).prod (gaussianReal 0 1) from rfl] at jA jB ⊢
    rw [integral_prod (μ := (P : Measure Ω)) (ν := gaussianReal 0 1)
      (fun x => hol (A (Resampling.field φ W p.i x))) jA,
      integral_prod (μ := (P : Measure Ω)) (ν := gaussianReal 0 1)
      (fun x => hol (B (Resampling.field φ W p.i x))) jB,
      ← integral_sub jA.integral_prod_left jB.integral_prod_left]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (jA.integral_prod_left.sub jB.integral_prod_left).norm
      (integrable_const _) (conditional hp hη hσ p φ W hc f)).trans_eq ?_
    simp
  have hh := (Complex.abs_re_le_norm _).trans he
  have hr (U : Ω → ℂ) (iU : Integrable U (P : Measure Ω)) :
      (∫ ω, U ω ∂(P : Measure Ω)).re = ∫ ω, (U ω).re ∂(P : Measure Ω) :=
    (integral_re iU).symm
  rw [Complex.sub_re,hr _ iA,hr _ iB] at hh
  exact hh

end Original
end Critical.Trajectory.FirstContact
