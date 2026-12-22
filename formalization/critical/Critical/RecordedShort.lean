import Critical.ShortTrials
import Critical.BandRun

/-!
# Short tests on a recorded band

The real inverse, both ends of the damped insertion path, the projection
and the Gaussian product are fixed by a single recorded point. The input
for the insertion consists of the local charges for its full prefix.
-/
noncomputable section
namespace Critical.ShortTest
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N B ξ a : ℝ} (b : Record.Band φ W N B ξ a) (p : Translates) (d : ℝ)

theorem Translates.measurable_eval {Z : Type*} [MeasurableSpace Z]
    {L : Z → UnitTorusOperator} (hf : Continuous p.f) (hL : Measurable L) :
    Measurable (fun x : Z × UnitTorus => p.eval (L x.1) x.2) := by
  have hv : Continuous (fun x : UnitTorusOperator × UnitTorus => p.f x.2) :=
    hf.comp continuous_snd
  have hq : Continuous (fun x : UnitTorusOperator × UnitTorus => p.eval x.1 x.2) :=
    (Complex.continuous_re.comp (hv.inner (continuous_fst.clm_apply hv))).div_const _
  exact hq.measurable.comp ((hL.comp measurable_fst).prodMk measurable_snd)

private def damping (β N : ℝ) := Real.exp (-20*β*N)

/-- The screened inverse is the only freely supplied operator endpoint.
Its comparison is with the final mask at the prescribed damping. -/
structure RecordedObservation where
  R : Ω × ℝ → UnitTorusOperator
  Y : Ω × ℝ → ℝ
  shift : ℝ
  H : ℝ
  C : ℝ
  δ : ℝ
  pos : 0 ≤ C ∧ 0 ≤ δ
  run : b.layers.Prefix (damping b.β N) b.spec.stages.k H
  screen : ∀ ω ∉ b.spec.interpolated.excluded,
    Nonempty (ScreenEnd (b.layers.start (damping b.β N) b.spec.stages.k ω) (R ω) C δ)
  right_meas : Measurable (fun x : (Ω × ℝ) × UnitTorus => p.eval (R x.1) x.2)
  stationary : ∀ L ∈ ({b.R,R} : Set (Ω × ℝ → UnitTorusOperator)), ∀ z,
    (normalProduct P : Measure (Ω × ℝ)).map (fun ω => p.eval (L ω) z) =
    (normalProduct P : Measure (Ω × ℝ)).map (fun ω => p.eval (L ω) 0)
  changed : Set (Ω × ℝ)
  changed_meas : MeasurableSet changed
  unchanged : ∀ ω ∉ changed, p.eval (R ω) 0 - shift = Y ω
  budget : 4*|N⁻¹|^3 / p.w^2 *
    ((damping b.β N / Real.exp (6*N)^2 + δ)*p.C +
      (damping b.β N * (4 * Real.exp (2*ξ*N)) * (b.C * Real.exp (4*b.β*N)) + H + C)*(p.B*p.w^4)) +
    B*Real.exp (-a*N) * 2 + (normalProduct P : Measure (Ω × ℝ)).real changed * 2 ≤
      d/12*(N⁻¹)^11
  measurable : Measurable Y
  terms : Third.Contractions (normalProduct P : Measure (Ω × ℝ)) Y N⁻¹ d
  moment : Integrable (fun x => |Y x|^5) (normalProduct P : Measure (Ω × ℝ))
  centered : (∫ x, Y x ∂(normalProduct P : Measure (Ω × ℝ))) = 0
  fifth : 400*(N⁻¹)^4*(1+∫ x, |Y x|^5 ∂(normalProduct P : Measure (Ω × ℝ)))^2 ≤ d

namespace RecordedObservation
variable {b p d} (h : RecordedObservation b p d)

def coupling (hf : Continuous p.f) :
    Coupling b.spec p (Real.exp (-20*b.spec.β*N)) N⁻¹ d h.Y h.shift where
  A := b.R
  I := b.layers.start (damping b.β N) 0
  D := b.layers.start (damping b.β N) b.spec.stages.k
  R := h.R
  H := h.H
  C := h.C
  δ := h.δ
  pos := ⟨(Real.exp_pos _).le,h.pos⟩
  version := b.version
  real := b.real
  damp := b.damped (damping b.β N) h.run.pos
  path := b.path h.run
  complete := rfl
  screen := h.screen
  left_meas := p.measurable_eval hf b.measurable_R
  right_meas := h.right_meas
  stationary := h.stationary
  changed := h.changed
  changed_meas := h.changed_meas
  unchanged := h.unchanged
  budget := h.budget

def observation (hf : Continuous p.f) : Observation Ω (b.p.law φ W) p N d where
  B := B
  ξ := ξ
  a := a
  spec := b.spec
  Y := h.Y
  shift := h.shift
  measurable := h.measurable
  path := h.coupling hf
  terms := h.terms
  moment := h.moment
  centered := h.centered
  fifth := h.fifth

end RecordedObservation

variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)

/-- The law of each recorded point agrees with the coarse law at that
vertex. All observations live on the original white noise space times
one independent normal coordinate. -/
def RecordedExperiments (c : ℝ) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) : Prop :=
  ∀ (i : ℕ → Cutoff) (x : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop S.cutoff → Tendsto x atTop (𝓝 m) →
    ∃ r C d : ℝ, 0 < r ∧ 18*r < c/2 ∧ 0 < d ∧ ∀ᶠ j in atTop,
      ∃ f : Family K (Real.exp (-r*scale j)) C,
        ∀ᶠ n in atTop, ∃ (p : K) (B ξ a : ℝ) (b : Record.Band φ W (scale j) B ξ a),
          b.p.law φ W = e (S.coarse j (S.data (i n) (x n) j)) ∧
          Nonempty (RecordedObservation b (f.translates p) d)

variable {e S} {c : ℝ}
theorem RecordedExperiments.experiments (h : RecordedExperiments e S c φ W) :
    Experiments e S c Ω := by
  intro i x m hi hx
  obtain ⟨r,C,d,hr,hs,hd,hj⟩ := h i x m hi hx
  refine ⟨r,C,d,hr,hs,hd,?_⟩
  filter_upwards [hj] with j h₁
  obtain ⟨f,hf⟩ := h₁
  refine ⟨f,?_⟩
  filter_upwards [hf] with n hn
  obtain ⟨p,B,ξ,a,b,hl,⟨q⟩⟩ := hn
  refine ⟨p,?_⟩
  rw [← hl]
  exact ⟨q.observation (continuous_unitTorusTranslation (f.f p))⟩

end Critical.ShortTest
