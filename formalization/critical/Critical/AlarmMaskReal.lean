import Critical.AlarmMaskTight

/-! The domain solution for a real lifted input is already real.
No imaginary part of a weakly convergent response is discarded. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


theorem chart_conj (z : UnitTorus) (L : ℝ) [Fact (0 < L)] (u : UnitTorusL2) :
    chart z L (unitTorusL2Conjugation u) = chart z L u := by
  let T := torusTranslationIsometry (-z)
  let J := unitTorusL2Conjugation
  have he : ∀ᵐ y ∂(volume : Measure UnitTorus), T (J u) y = conj (T u y) := by
    have hp : MeasurePreserving (fun y : UnitTorus => y-(-z)) volume volume := by
      simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
        (measurePreserving_add_right (volume : Measure UnitTorus) (-(-z)))
    filter_upwards [torusTranslationIsometry_coe (-z) (J u),torusTranslationIsometry_coe (-z) u,
      hp.quasiMeasurePreserving.ae (unitTorusL2Conjugation_coe u)] with y h h' hx
    exact h.trans (hx.trans (congrArg conj h'.symm))
  have he' := (rareTorusDilation_measurePreserving L).quasiMeasurePreserving.ae
    (Measure.ae_smul_measure he (ENNReal.ofReal (L^4)))
  have hh := (torusProjection4_centered_measurePreserving L).quasiMeasurePreserving.ae he'
  apply Lp.ext
  filter_upwards [rareCenteredUnitRealification_coe L (T (J u)),
    rareCenteredUnitRealification_coe L (T u),
    (ae_restrict_iff' (centeredFundamentalCell4_measurable L)).mp hh] with x hx hy ht
  change rareCenteredUnitRealification L (T (J u)) x = rareCenteredUnitRealification L (T u) x
  rw [hx,hy]
  by_cases hu : x ∈ centeredFundamentalCell4 L
  · have hh' := ht hu
    change T (J u) (rareTorusDilation L (torusProjection4 L x)) =
      conj (T u (rareTorusDilation L (torusProjection4 L x))) at hh'
    rw [rareTorusDilation_projection] at hh'
    rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu,hh',Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,Complex.conj_re]
  · rw [Set.indicator_of_not_mem hu,Set.indicator_of_not_mem hu]

theorem Window.lift_real (b : Window) (f : EuclideanRealL2) :
    unitTorusL2Conjugation (b.view.adjoint f) = b.view.adjoint f := by
  apply ext_inner_right ℝ
  intro u
  have he := inner_unitTorusL2Conjugation (b.view.adjoint f) (unitTorusL2Conjugation u)
  rw [unitTorusL2Conjugation_involutive] at he
  rw [real_pair,he,Complex.conj_re,b.lift_pair,real_pair,b.lift_pair]
  rw [show b.view (unitTorusL2Conjugation u) = b.view u from @chart_conj b.z b.L ⟨b.lpos⟩ u]

theorem Track.u_real {b : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω}
    (x : Track b ω) (hr : b.p.Origin W φ L B) (d : ℕ) (f : EuclideanRealL2) :
    unitTorusL2Conjugation (x.u d f) = (x.u d f:UnitTorusL2) := by
  let w := b.site.window ω
  let g := ((b.time⁻¹:ℝ):ℂ) • w.view.adjoint f
  have he : Reflects (Local.op b.p.a (x.level d).A (x.level d).s) := by
    rw [x.Hamiltonian]
    exact hr.reflects _ _ (x.level d).stage.pos
  have hm : Local.op b.p.a (x.level d).A (x.level d).s (x.u d f) = g :=
    (x.level d).stage.eqn.apply_inverse _
  have hh := (x.level d).stage.eqn.inverse_apply (unitTorusDomainConjugation (x.u d f))
  have hg : unitTorusL2Conjugation g = g := by
    unfold g
    rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal,w.lift_real]
  have he' : Reflects (Local.op (b.site.window ω).a (x.level d).A (x.level d).s) := he
  have hm' : Local.op (b.site.window ω).a (x.level d).A (x.level d).s (x.u d f) = g := hm
  rw [he' _,hm',hg] at hh
  exact hh.symm

end Critical.Shield.Alarm
