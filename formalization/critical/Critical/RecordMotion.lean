import Critical.RecordOriginal

/-!
# Continuity of the anisotropic physical law at fixed cutoff

The bare Green operator provides common coordinates on the Fourier
domain. In these coordinates the unbounded kinetic energy becomes a
bounded operator which is Lipschitz in the matrix entries. At every
sample where the physical inverse exists, continuity of bounded
inversion applies. The final limit uses only bounded continuous tests,
so there is no integrability requirement on the random inverse norm.
-/
noncomputable section
namespace Critical.Record.Point
open PAM4D FixedMass Readout MeasureTheory Modes Filter
open scoped FixedMass Topology BoundedContinuousFunction
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {N L : ℝ}

private def chart : UnitTorusL2 →ₗ[ℂ] UnitTorusDomain :=
  (bareGreen 1 zero_lt_one).toLinearMap.codRestrict UnitTorusDomain
    (bareGreen_isDomainInverse 1 zero_lt_one).inDomain

private theorem chart_apply (u : UnitTorusL2) : torusFreeGenerator 1 (chart u) = u := by
  rw [← show bareDomainOperator 1 = torusFreeGenerator 1 by simp [bareDomainOperator]]
  exact (bareGreen_isDomainInverse 1 zero_lt_one).apply_inverse u

private def principal (q : Point N L) : Operator :=
  (q.kinetic.D.comp chart).mkContinuous (3/2) (by
    intro u
    have h := q.kinetic.near (chart u)
    have h' := norm_sub_norm_le (q.kinetic.D (chart u)) (torusFreeGenerator 1 (chart u))
    rw [chart_apply] at h h'
    change ‖q.kinetic.D (chart u)‖ ≤ _
    linarith only [h,h'])

private theorem principal_change (p q : Point N L) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i j, |p.G i j - q.G i j| ≤ ε) :
    ‖p.principal - q.principal‖ ≤ 4*ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hh := matrixKinetic_change (matrixCube_of_upper p.symm p.cube)
    (matrixCube_of_upper q.symm q.cube) he h (chart u)
  rw [chart_apply] at hh
  exact hh

private def potential (q : Point N L) (f : FieldSample) : Operator :=
  ((q.c-1:ℝ):ℂ) • (1:Operator) - (q.g:ℂ) • torusMultiplicationCLM f

private def factor (q : Point N L) (f : FieldSample) : Operator :=
  q.principal + q.potential f * bareGreen 1 zero_lt_one

private theorem factor_apply (q : Point N L) (f : FieldSample) (u : UnitTorusL2) :
    q.factor f u = q.operator f (chart u) := rfl

/-- An inverse on the physical domain furnishes a unit in the algebra
of bounded operators. Invertibility is used only at the given field. -/
private theorem factor_spec (q : Point N L) (f : FieldSample) {R : Operator}
    (hi : IsDomainInverse (q.operator f) R) :
    IsUnit (q.factor f) ∧ R = bareGreen 1 zero_lt_one * Ring.inverse (q.factor f) := by
  have hf (u : UnitTorusL2) : R (q.factor f u) = bareGreen 1 zero_lt_one u := by
    rw [factor_apply]
    exact hi.inverse_apply _
  have hu : IsUnit (q.factor f) := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    constructor
    · intro u v huv
      have hh : chart u = chart v :=
        Subtype.ext ((hf u).symm.trans ((congrArg R huv).trans (hf v)))
      exact (chart_apply u).symm.trans
        ((congrArg (torusFreeGenerator 1) hh).trans (chart_apply v))
    · intro u
      let g : UnitTorusDomain := ⟨R u,hi.inDomain u⟩
      refine ⟨bareDomainOperator 1 g,?_⟩
      have hh : chart (bareDomainOperator 1 g) = g :=
        Subtype.ext ((bareGreen_isDomainInverse 1 zero_lt_one).inverse_apply g)
      rw [factor_apply,hh]
      exact hi.apply_inverse u
  have hh : R * q.factor f = bareGreen 1 zero_lt_one := ContinuousLinearMap.ext hf
  refine ⟨hu,?_⟩
  rw [← hh,mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one]

variable (p : ℕ → Point N L) (q : Point N L)

private theorem principal_tendsto
    (hG : ∀ i j, Tendsto (fun n => (p n).G i j) atTop (𝓝 (q.G i j))) :
    Tendsto (fun n => (p n).principal) atTop (𝓝 q.principal) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hu : ∀ᶠ n in atTop, ∀ i j, |(p n).G i j - q.G i j| ≤ ε/8 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hG i j) (ε/8) (by positivity)] with n hn
    rw [Real.dist_eq] at hn
    exact hn.le
  filter_upwards [hu] with n hn
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (principal_change _ _ (by positivity : 0 ≤ ε/8) hn)
    (by linarith only [he])

private theorem factor_tendsto (f : FieldSample)
    (hc : Tendsto (fun n => (p n).c) atTop (𝓝 q.c))
    (hg : Tendsto (fun n => (p n).g) atTop (𝓝 q.g))
    (hG : ∀ i j, Tendsto (fun n => (p n).G i j) atTop (𝓝 (q.G i j))) :
    Tendsto (fun n => (p n).factor f) atTop (𝓝 (q.factor f)) := by
  have hu : Tendsto (fun n => (p n).potential f) atTop (𝓝 (q.potential f)) := by
    unfold potential
    exact (((Complex.continuous_ofReal.tendsto _).comp
      (hc.sub tendsto_const_nhds)).smul tendsto_const_nhds).sub
      (((Complex.continuous_ofReal.tendsto _).comp hg).smul tendsto_const_nhds)
  exact (principal_tendsto p q hG).add (hu.mul tendsto_const_nhds)

/-- Continuity of two-sided inverses in operator norm for a fixed field. -/
theorem inverse_tendsto (f : FieldSample)
    (hc : Tendsto (fun n => (p n).c) atTop (𝓝 q.c))
    (hg : Tendsto (fun n => (p n).g) atTop (𝓝 q.g))
    (hG : ∀ i j, Tendsto (fun n => (p n).G i j) atTop (𝓝 (q.G i j)))
    {R : ℕ → Operator} {S : Operator}
    (hp : ∀ n, IsDomainInverse ((p n).operator f) (R n))
    (hq : IsDomainInverse (q.operator f) S) :
    Tendsto R atTop (𝓝 S) := by
  obtain ⟨hu,hs⟩ := q.factor_spec f hq
  have hi : ContinuousAt Ring.inverse (q.factor f) := by
    obtain ⟨v,hv⟩ := hu
    rw [← hv]
    exact NormedRing.inverse_continuousAt v
  rw [hs]
  exact (tendsto_const_nhds.mul (hi.tendsto.comp
    (factor_tendsto p q f hc hg hG))).congr'
      (.of_forall fun n => ((p n).factor_spec f (hp n)).2.symm)

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem original_tendsto (hε : ∀ n, (p n).i.ε = q.i.ε)
    (hc : Tendsto (fun n => (p n).c) atTop (𝓝 q.c))
    (hg : Tendsto (fun n => (p n).g) atTop (𝓝 q.g))
    (hG : ∀ i j, Tendsto (fun n => (p n).G i j) atTop (𝓝 (q.G i j))) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n => (p n).original φ W ω) atTop (𝓝 (q.original φ W ω)) := by
  filter_upwards [q.original_inverse φ W,ae_all_iff.mpr fun n => (p n).original_inverse φ W]
    with ω hq hp
  simp only [original,hε] at hp ⊢
  exact (kernel16_continuous.tendsto _).comp
    (inverse_tendsto p q _ hc hg hG hp hq)

/-- The physical probability law varies continuously with the matrix,
mass and coupling when the mollification radius is kept fixed. -/
theorem law_tendsto (hε : ∀ n, (p n).i.ε = q.i.ε)
    (hc : Tendsto (fun n => (p n).c) atTop (𝓝 q.c))
    (hg : Tendsto (fun n => (p n).g) atTop (𝓝 q.g))
    (hG : ∀ i j, Tendsto (fun n => (p n).G i j) atTop (𝓝 (q.G i j))) :
    Tendsto (fun n => (p n).law φ W) atTop (𝓝 (q.law φ W)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have eq (z : Point N L) : (∫ x, F x ∂(z.law φ W : Measure Fourier)) =
      ∫ ω, F (z.original φ W ω) ∂(P : Measure Ω) := by
    rw [← z.original_law φ W]
    exact integral_map (z.original_measurable φ W).aemeasurable
      F.continuous.measurable.aestronglyMeasurable
  simp only [eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖)
    (.of_forall fun n => (F.continuous.measurable.comp
      ((p n).original_measurable φ W)).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ => F.norm_coe_le_norm _) (integrable_const _) ?_
  filter_upwards [original_tendsto p q φ W hε hc hg hG] with ω hω
  exact (F.continuous.tendsto _).comp hω

end Critical.Record.Point
