import Critical.RecordMotion

/-! Extension of Critical.Record.Point.inverse_tendsto to a moving realized field.
The fixed-cutoff factorization is repeated because its auxiliary maps are
private in RecordMotion.lean. -/
noncomputable section
namespace Critical.Record.Point
open PAM4D FixedMass Readout MeasureTheory Modes Filter
open scoped FixedMass Topology BoundedContinuousFunction
local instance sweepMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {N L : ℝ}

private def affineChart : UnitTorusL2 →ₗ[ℂ] UnitTorusDomain :=
  (bareGreen 1 zero_lt_one).toLinearMap.codRestrict UnitTorusDomain
    (bareGreen_isDomainInverse 1 zero_lt_one).inDomain

private theorem affineChart_apply (u : UnitTorusL2) : torusFreeGenerator 1 (affineChart u) = u := by
  rw [← show bareDomainOperator 1 = torusFreeGenerator 1 by simp [bareDomainOperator]]
  exact (bareGreen_isDomainInverse 1 zero_lt_one).apply_inverse u

private def affinePrincipal (q : Point N L) : Operator :=
  (q.kinetic.D.comp affineChart).mkContinuous (3/2) (by
    intro u
    have h := q.kinetic.near (affineChart u)
    have h' := norm_sub_norm_le (q.kinetic.D (affineChart u)) (torusFreeGenerator 1 (affineChart u))
    rw [affineChart_apply] at h h'
    change ‖q.kinetic.D (affineChart u)‖ ≤ _
    linarith only [h,h'])

private theorem affinePrincipal_change (p q : Point N L) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i j, |p.G i j - q.G i j| ≤ ε) :
    ‖p.affinePrincipal - q.affinePrincipal‖ ≤ 4*ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hh := matrixKinetic_change (matrixCube_of_upper p.symm p.cube)
    (matrixCube_of_upper q.symm q.cube) he h (affineChart u)
  rw [affineChart_apply] at hh
  exact hh

private def affinePotential (q : Point N L) (f : FieldSample) : Operator :=
  ((q.c-1:ℝ):ℂ) • (1:Operator) - (q.g:ℂ) • torusMultiplicationCLM f

private def affineFactor (q : Point N L) (f : FieldSample) : Operator :=
  q.affinePrincipal + q.affinePotential f * bareGreen 1 zero_lt_one

private theorem affineFactor_apply (q : Point N L) (f : FieldSample) (u : UnitTorusL2) :
    q.affineFactor f u = q.operator f (affineChart u) := rfl

/-- An inverse on the physical domain furnishes a unit in the algebra
of bounded operators. Invertibility is used only at the given field. -/
private theorem affineFactor_spec (q : Point N L) (f : FieldSample) {R : Operator}
    (hi : IsDomainInverse (q.operator f) R) :
    IsUnit (q.affineFactor f) ∧ R = bareGreen 1 zero_lt_one * Ring.inverse (q.affineFactor f) := by
  have hf (u : UnitTorusL2) : R (q.affineFactor f u) = bareGreen 1 zero_lt_one u := by
    rw [affineFactor_apply]
    exact hi.inverse_apply _
  have hu : IsUnit (q.affineFactor f) := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    constructor
    · intro u v huv
      have hh : affineChart u = affineChart v :=
        Subtype.ext ((hf u).symm.trans ((congrArg R huv).trans (hf v)))
      exact (affineChart_apply u).symm.trans
        ((congrArg (torusFreeGenerator 1) hh).trans (affineChart_apply v))
    · intro u
      let g : UnitTorusDomain := ⟨R u,hi.inDomain u⟩
      refine ⟨bareDomainOperator 1 g,?_⟩
      have hh : affineChart (bareDomainOperator 1 g) = g :=
        Subtype.ext ((bareGreen_isDomainInverse 1 zero_lt_one).inverse_apply g)
      rw [affineFactor_apply,hh]
      exact hi.apply_inverse u
  have hh : R * q.affineFactor f = bareGreen 1 zero_lt_one := ContinuousLinearMap.ext hf
  refine ⟨hu,?_⟩
  rw [← hh,mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one]

variable (p : ℕ → Point N L) (q : Point N L)

private theorem affinePrincipal_tendsto
    (hG : ∀ i j, Tendsto (fun n => (p n).G i j) atTop (𝓝 (q.G i j))) :
    Tendsto (fun n => (p n).affinePrincipal) atTop (𝓝 q.affinePrincipal) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hu : ∀ᶠ n in atTop, ∀ i j, |(p n).G i j - q.G i j| ≤ ε/8 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hG i j) (ε/8) (by positivity)] with n hn
    rw [Real.dist_eq] at hn
    exact hn.le
  filter_upwards [hu] with n hn
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (affinePrincipal_change _ _ (by positivity : 0 ≤ ε/8) hn)
    (by linarith only [he])

private theorem affineFactor_tendsto {a : ℕ → FieldSample} (f : FieldSample)
    (ha : Tendsto a atTop (𝓝 f))
    (hc : Tendsto (fun n => (p n).c) atTop (𝓝 q.c))
    (hg : Tendsto (fun n => (p n).g) atTop (𝓝 q.g))
    (hG : ∀ i j, Tendsto (fun n => (p n).G i j) atTop (𝓝 (q.G i j))) :
    Tendsto (fun n => (p n).affineFactor (a n)) atTop (𝓝 (q.affineFactor f)) := by
  have hu : Tendsto (fun n => (p n).affinePotential (a n)) atTop (𝓝 (q.affinePotential f)) := by
    unfold affinePotential
    exact (((Complex.continuous_ofReal.tendsto _).comp
      (hc.sub tendsto_const_nhds)).smul tendsto_const_nhds).sub
      (((Complex.continuous_ofReal.tendsto _).comp hg).smul (torusMultiplicationCLM.continuous.tendsto _ |>.comp ha))
  exact (affinePrincipal_tendsto p q hG).add (hu.mul tendsto_const_nhds)

/-- Continuity of two-sided inverses in operator norm for converging fields. -/
theorem shape_inverse_tendsto {a : ℕ → FieldSample} (f : FieldSample)
    (ha : Tendsto a atTop (𝓝 f))
    (hc : Tendsto (fun n => (p n).c) atTop (𝓝 q.c))
    (hg : Tendsto (fun n => (p n).g) atTop (𝓝 q.g))
    (hG : ∀ i j, Tendsto (fun n => (p n).G i j) atTop (𝓝 (q.G i j)))
    {R : ℕ → Operator} {S : Operator}
    (hp : ∀ n, IsDomainInverse ((p n).operator (a n)) (R n))
    (hq : IsDomainInverse (q.operator f) S) :
    Tendsto R atTop (𝓝 S) := by
  obtain ⟨hu,hs⟩ := q.affineFactor_spec f hq
  have hi : ContinuousAt Ring.inverse (q.affineFactor f) := by
    obtain ⟨v,hv⟩ := hu
    rw [← hv]
    exact NormedRing.inverse_continuousAt v
  rw [hs]
  exact (tendsto_const_nhds.mul (hi.tendsto.comp
    (affineFactor_tendsto p q f ha hc hg hG))).congr'
      (.of_forall fun n => ((p n).affineFactor_spec _ (hp n)).2.symm)


end Critical.Record.Point
