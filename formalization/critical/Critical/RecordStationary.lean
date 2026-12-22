import Critical.RecordedEnd
import Critical.RecordOriginal
import FixedMass.MicroscopicNoiseSymmetry

/-!
# Translation invariance of the actual recorded inverse

The anisotropic kinetic operator commutes with translation on its Fourier
domain. Translation of a continuous noise sample conjugates both the
perturbation and the domain inverse. Equality in law then uses the
stationary mollified white noise on the original probability space.
-/
noncomputable section
namespace Critical
open PAM4D FixedMass Readout MeasureTheory Filter Topology Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

namespace Record
namespace Point
variable {N L : ℝ} (p : Point N L)

def translateField (z : UnitTorus) (f : FieldSample) : FieldSample :=
  f.comp ⟨fun x => x-z,continuous_id.sub continuous_const⟩

private theorem repr_translate (z : UnitTorus) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (torusTranslationIsometry z f) k =
      (torusOperatorFourierBasis 1).repr f k * conj (torusOperatorModeFn 1 k z) := by
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    ← inner_conj_symm,ShortTest.translate_mode,map_mul,starRingEnd_self_apply]

theorem green_translate (z : UnitTorus) (f : UnitTorusL2) :
    torusTranslationIsometry z (p.kinetic.G f) = p.kinetic.G (torusTranslationIsometry z f) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  unfold kinetic matrixKinetic
  rw [repr_translate,symbolGreen_repr,symbolGreen_repr,repr_translate,mul_assoc]

/-- Use the bounded Green operator to stay inside the unbounded domain. -/
def translateDomain (z : UnitTorus) (u : UnitTorusDomain) : UnitTorusDomain :=
  ⟨p.kinetic.G (torusTranslationIsometry z (p.kinetic.D u)),p.kinetic.inv.inDomain _⟩

theorem translateDomain_coe (z : UnitTorus) (u : UnitTorusDomain) :
    (p.translateDomain z u : UnitTorusL2) = torusTranslationIsometry z (u:UnitTorusL2) := by
  change p.kinetic.G (torusTranslationIsometry z (p.kinetic.D u)) = _
  rw [← p.green_translate,p.kinetic.inv.inverse_apply]

theorem operator_translate (z : UnitTorus) (f : FieldSample) (u : UnitTorusDomain) :
    p.operator (translateField z f) (p.translateDomain z u) =
      torusTranslationIsometry z (p.operator f u) := by
  have hK : p.kinetic.D (p.translateDomain z u) =
      torusTranslationIsometry z (p.kinetic.D u) := p.kinetic.inv.apply_inverse _
  have hV : torusScaledNoiseOperator (p.g:ℂ) (translateField z f) =
      torusTranslateOperator z (torusScaledNoiseOperator (p.g:ℂ) f) := by
    rw [torusScaledNoiseOperator,torusScaledNoiseOperator,torusMultiplicationCLM_apply,
      torusMultiplicationCLM_apply,torusTranslateOperator_smul,torusTranslateOperator_multiplication]
    rfl
  rw [p.operator_apply,p.operator_apply,hK,p.translateDomain_coe,hV,
    torusTranslateOperator_apply,LinearIsometryEquiv.symm_apply_apply,map_sub,map_add,map_smul]

theorem inverse_translate (z : UnitTorus) {f : FieldSample} {R : Operator}
    (h : IsDomainInverse (p.operator f) R) :
    IsDomainInverse (p.operator (translateField z f)) (torusTranslateOperator z R) := by
  let T := torusTranslationIsometry z
  let u (g : UnitTorusL2) : UnitTorusDomain := ⟨R (T.symm g),h.inDomain _⟩
  have hc (g : UnitTorusL2) :
      (p.translateDomain z (u g) : UnitTorusL2) = torusTranslateOperator z R g :=
    p.translateDomain_coe _ _
  refine ⟨fun g => (hc g) ▸ (p.translateDomain z (u g)).property,?_,?_⟩
  · intro g
    rw [show (⟨torusTranslateOperator z R g,_⟩ : UnitTorusDomain) =
      p.translateDomain z (u g) from Subtype.ext (hc g).symm,p.operator_translate]
    exact (congrArg T (h.apply_inverse (T.symm g))).trans (T.apply_symm_apply g)
  · intro v
    let w := p.translateDomain (-z) v
    have hw : p.translateDomain z w = v := by
      apply Subtype.ext
      rw [p.translateDomain_coe,show (w:UnitTorusL2) = _ from p.translateDomain_coe (-z) v,
        ← torusTranslationIsometry_symm,LinearIsometryEquiv.apply_symm_apply]
    rw [← hw,p.operator_translate,torusTranslateOperator_apply,
      LinearIsometryEquiv.symm_apply_apply,h.inverse_apply,p.translateDomain_coe z w]

theorem direct_translate (z : UnitTorus) {f : FieldSample} (hf : ∀ x, (f x).im = 0)
    (h : IsDomainInverse (p.operator f) (p.directInverse f)) :
    p.directInverse (translateField z f) = torusTranslateOperator z (p.directInverse f) := by
  have hi := p.inverse_translate z h
  have hr : ∀ x, (translateField z f x).im = 0 := fun x => hf (x-z)
  rw [← p.direct_eq hr] at hi
  exact (p.direct.resolver.inverse_of_exists hi).unique hi

theorem conjugate_continuous (z : UnitTorus) :
    Continuous (torusTranslateOperator z : Operator → Operator) := by
  let T := torusTranslationIsometry z
  change Continuous (fun R : Operator => T.toLinearIsometry.toContinuousLinearMap.comp
    (R.comp T.symm.toLinearIsometry.toContinuousLinearMap))
  exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem direct_stationary (z : UnitTorus) :
    ((P : Measure Ω).map (φ.sample W p.i.ε)).map
      (torusTranslateOperator z ∘ p.directInverse) =
      ((P : Measure Ω).map (φ.sample W p.i.ε)).map p.directInverse := by
  have hp : MeasurePreserving (translateField z)
      ((P : Measure Ω).map (φ.sample W p.i.ε)) ((P : Measure Ω).map (φ.sample W p.i.ε)) :=
    φ.measurePreserving_sample_translate W p.i.positive z
  calc
    _ = ((P : Measure Ω).map (φ.sample W p.i.ε)).map (p.directInverse ∘ translateField z) := by
      rw [Measure.map_map ((conjugate_continuous z).measurable.comp p.directInverse_measurable)
        (φ.measurable_sample W p.i.ε),Measure.map_map
        (p.directInverse_measurable.comp hp.measurable) (φ.measurable_sample W p.i.ε)]
      exact Measure.map_congr ((p.original_inverse φ W).mono fun ω hω =>
        (p.direct_translate z (φ.sample_real W p.i.ε ω) hω).symm)
    _ = _ := by rw [← Measure.map_map p.directInverse_measurable hp.measurable,hp.map_eq]

end Point

namespace Band
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N B ξ a : ℝ} (b : Band φ W N B ξ a)

theorem R_law : (normalProduct P : Measure (Ω × ℝ)).map b.R =
    ((P : Measure Ω).map (φ.sample W b.p.i.ε)).map b.p.directInverse := by
  rw [← Resampling.field_law φ W b.p.i,Measure.map_map b.p.directInverse_measurable
    (Resampling.field_measurable φ W b.p.i)]
  exact Measure.map_congr ((b.p.ae_direct_eq φ W).mono fun _ hx => hx.symm)

theorem stationary_operator (z : UnitTorus) :
    (normalProduct P : Measure (Ω × ℝ)).map (torusTranslateOperator z ∘ b.R) =
    (normalProduct P : Measure (Ω × ℝ)).map b.R := by
  rw [← Measure.map_map (Point.conjugate_continuous z).measurable b.measurable_R,b.R_law,
    Measure.map_map (Point.conjugate_continuous z).measurable b.p.directInverse_measurable]
  exact b.p.direct_stationary φ W z

theorem stationary (f : UnitTorusL2) (w : ℝ) (z : UnitTorus) :
    (normalProduct P : Measure (Ω × ℝ)).map
      (fun ω => (⟪torusTranslationIsometry z f,b.R ω (torusTranslationIsometry z f)⟫_ℂ).re/w^2) =
    (normalProduct P : Measure (Ω × ℝ)).map
      (fun ω => (⟪torusTranslationIsometry 0 f,b.R ω (torusTranslationIsometry 0 f)⟫_ℂ).re/w^2) := by
  let F (R : Operator) := (⟪torusTranslationIsometry z f,R (torusTranslationIsometry z f)⟫_ℂ).re/w^2
  have hF : Continuous F :=
    (Complex.continuous_re.comp (continuous_const.inner
      (continuous_id.clm_apply continuous_const))).div_const _
  have h₀ : torusTranslationIsometry 0 f = f := by
    apply Lp.ext
    simpa using torusTranslationIsometry_coe 0 f
  change (normalProduct P : Measure (Ω × ℝ)).map (F ∘ b.R) = _
  rw [← Measure.map_map hF.measurable b.measurable_R,← b.stationary_operator z,
    Measure.map_map hF.measurable ((Point.conjugate_continuous z).measurable.comp b.measurable_R)]
  apply Measure.map_congr
  exact .of_forall fun ω => by
    simp only [Function.comp_apply,F,h₀,torusTranslateOperator_apply,
      LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.inner_map_map]

end Band
end Record

namespace ShortTest
open PositiveEnd
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N B ξ a : ℝ} (b : Record.Band φ W N B ξ a) (p : Translates) (d : ℝ)

/-- Only the terminal *input* to screening must transform under translations.
The coupling permits different realizations of the same law at the two
coordinates and imposes no equivariance of intermediate grids. -/
def TerminalCovariant : Prop :=
  ∀ z : UnitTorus, ∃ π : Measure ((Ω × ℝ) × (Ω × ℝ)),
    π.map Prod.fst = (normalProduct P : Measure (Ω × ℝ)) ∧
    π.map Prod.snd = (normalProduct P : Measure (Ω × ℝ)) ∧
    ∀ᵐ x ∂π, ∀ u : UnitTorusDomain,
      (b.atLayer b.layers.k).A x.2 (b.p.translateDomain z u) =
        torusTranslationIsometry z ((b.atLayer b.layers.k).A x.1 u)

private theorem commutes (q : RealAxis.HeatSymbol) (s : ℝ) (z : UnitTorus)
    (u : UnitTorusL2) :
    q.L s (torusTranslationIsometry z u) = torusTranslationIsometry z (q.L s u) := by
  have h : torusTranslateOperator z (q.L s) = q.L s := by
    unfold RealAxis.HeatSymbol.L
    exact torusTranslateOperator_fourierMultiplier _ _ _ _
  rw [← h,torusTranslateOperator_apply,LinearIsometryEquiv.symm_apply_apply,h]

variable {b}
theorem TerminalCovariant.intertwine (h : PositiveEnd.Evolution b) {z : UnitTorus}
    {x y : Ω × ℝ} (hc : ∀ u : UnitTorusDomain,
      (b.atLayer b.layers.k).A y (b.p.translateDomain z u) =
        torusTranslationIsometry z ((b.atLayer b.layers.k).A x u))
    (f : UnitTorusL2) :
    PositiveEnd.inverse b y (torusTranslationIsometry z f) =
      torusTranslationIsometry z (PositiveEnd.inverse b x f) := by
  let A (ω : Ω × ℝ) := (reference b.p).screened (b.β*N) ((b.atLayer b.layers.k).A ω)
  have hx : IsDomainInverse (A x) (PositiveEnd.inverse b x) := inverse_spec b h x
  have hy : IsDomainInverse (A y) (PositiveEnd.inverse b y) := inverse_spec b h y
  let u : UnitTorusDomain := ⟨PositiveEnd.inverse b x f,hx.inDomain f⟩
  have he : A y (b.p.translateDomain z u) = torusTranslationIsometry z f := by
    calc
      _ = torusTranslationIsometry z (A x u) := by
        unfold A
        rw [RealAxis.HeatSymbol.screened_apply,RealAxis.HeatSymbol.screened_apply,
          hc,b.p.translateDomain_coe,commutes,map_add]
      _ = _ := congrArg (torusTranslationIsometry z) (hx.apply_inverse f)
  exact (congrArg (PositiveEnd.inverse b y) he.symm).trans
    ((hy.inverse_apply _).trans (b.p.translateDomain_coe z u))

theorem TerminalCovariant.stationary (q : TerminalCovariant b) (h : PositiveEnd.Evolution b)
    (f : UnitTorusL2) (w : ℝ) (z : UnitTorus) :
    (normalProduct P : Measure (Ω × ℝ)).map
      (fun ω => (⟪torusTranslationIsometry z f,
        PositiveEnd.inverse b ω (torusTranslationIsometry z f)⟫_ℂ).re/w^2) =
    (normalProduct P : Measure (Ω × ℝ)).map
      (fun ω => (⟪torusTranslationIsometry 0 f,
        PositiveEnd.inverse b ω (torusTranslationIsometry 0 f)⟫_ℂ).re/w^2) := by
  obtain ⟨π,hl,hr,hc⟩ := q z
  let F (a : UnitTorus) (R : Operator) :=
    (⟪torusTranslationIsometry a f,R (torusTranslationIsometry a f)⟫_ℂ).re/w^2
  have hF (a : UnitTorus) : Continuous (F a) :=
    (Complex.continuous_re.comp (continuous_const.inner
      (continuous_id.clm_apply continuous_const))).div_const _
  have h₀ : torusTranslationIsometry 0 f = f := by
    apply Lp.ext
    simpa using torusTranslationIsometry_coe 0 f
  change (normalProduct P : Measure (Ω × ℝ)).map (F z ∘ PositiveEnd.inverse b) =
    (normalProduct P : Measure (Ω × ℝ)).map (F 0 ∘ PositiveEnd.inverse b)
  conv_lhs => rw [← hr,Measure.map_map ((hF z).measurable.comp
    (PositiveEnd.measurable b)) measurable_snd]
  conv_rhs => rw [← hl,Measure.map_map ((hF 0).measurable.comp
    (PositiveEnd.measurable b)) measurable_fst]
  apply Measure.map_congr
  filter_upwards [hc] with x hx
  simp only [Function.comp_apply,F,h₀,intertwine h hx,LinearIsometryEquiv.inner_map_map]

variable (b)

/-- The only translation hypothesis concerns the input operator at the
cap radius. There is no stationarity assumption on a quadratic test
or on the physical operator. -/
structure PhysicalObservation where
  Y : Ω × ℝ → ℝ
  shift : ℝ
  H : ℝ
  run : b.layers.Prefix (sigma b) b.layers.k H
  evolution : PositiveEnd.Evolution b
  covariance : TerminalCovariant b
  changed : Set (Ω × ℝ)
  changed_meas : MeasurableSet changed
  unchanged : ∀ ω ∉ changed, p.eval (PositiveEnd.inverse b ω) 0 - shift = Y ω
  budget : 4*|N⁻¹|^3 / p.w^2 *
    ((sigma b / Real.exp (6*N)^2 + sigma b / Real.exp (6*N)^2)*p.C +
      (sigma b * (4 * Real.exp (2*ξ*N)) * (b.C * Real.exp (4*b.β*N)) + H +
        allowance b)*(p.B*p.w^4)) +
    B*Real.exp (-a*N) * 2 + (normalProduct P : Measure (Ω × ℝ)).real changed * 2 ≤
      d/12*(N⁻¹)^11
  measurable : Measurable Y
  terms : Third.Contractions (normalProduct P : Measure (Ω × ℝ)) Y N⁻¹ d
  moment : Integrable (fun x => |Y x|^5) (normalProduct P : Measure (Ω × ℝ))
  centered : (∫ x, Y x ∂(normalProduct P : Measure (Ω × ℝ))) = 0
  fifth : 400*(N⁻¹)^4*(1+∫ x, |Y x|^5 ∂(normalProduct P : Measure (Ω × ℝ)))^2 ≤ d

variable {b p d}

def PhysicalObservation.screened (h : PhysicalObservation b p d) (f : UnitTorusL2)
    (hf : ∀ z, p.f z = torusTranslationIsometry z f) : ScreenedObservation b p d where
  Y := h.Y
  shift := h.shift
  H := h.H
  run := h.run
  evolution := h.evolution
  stationary L hL z := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hL
    simp only [Translates.eval,hf]
    rcases hL with rfl | rfl
    · exact b.stationary f p.w z
    · exact h.covariance.stationary h.evolution f p.w z
  changed := h.changed
  changed_meas := h.changed_meas
  unchanged := h.unchanged
  budget := h.budget
  measurable := h.measurable
  terms := h.terms
  moment := h.moment
  centered := h.centered
  fifth := h.fifth

variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)

def PhysicalExperiments (c : ℝ) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) : Prop :=
  ∀ (i : ℕ → Cutoff) (x : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop S.cutoff → Tendsto x atTop (𝓝 m) →
    ∃ r C d : ℝ, 0 < r ∧ 18*r < c/2 ∧ 0 < d ∧ ∀ᶠ j in atTop,
      ∃ f : Family K (Real.exp (-r*scale j)) C,
        ∀ᶠ n in atTop, ∃ (p : K) (B ξ a : ℝ) (b : Record.Band φ W (scale j) B ξ a),
          b.p.law φ W = e (S.coarse j (S.data (i n) (x n) j)) ∧
          Nonempty (PhysicalObservation b (f.translates p) d)

variable {e S} {c : ℝ}
theorem PhysicalExperiments.screened (h : PhysicalExperiments e S c φ W) :
    ScreenedExperiments e S c φ W := by
  intro i x m hi hx
  obtain ⟨r,C,d,hr,hs,hd,hj⟩ := h i x m hi hx
  refine ⟨r,C,d,hr,hs,hd,?_⟩
  filter_upwards [hj] with j h₁
  obtain ⟨f,hf⟩ := h₁
  refine ⟨f,?_⟩
  filter_upwards [hf] with n hn
  obtain ⟨p,B,ξ,a,b,hl,⟨q⟩⟩ := hn
  exact ⟨p,B,ξ,a,b,hl,⟨q.screened (f.f p) (fun _ => rfl)⟩⟩

end ShortTest
end Critical
