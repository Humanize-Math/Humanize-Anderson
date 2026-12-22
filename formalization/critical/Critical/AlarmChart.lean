import Critical.AlarmMoveForm
import Critical.AlarmLimit
import FixedMass.RareCenteredGraphPairing
import FixedMass.RareCenteredResolvent
import FixedMass.RareRayleighDilationTail

/-! Translate the observation centre to the origin and use the real
Euclidean chart on the expanding torus. This choice makes the lift of
a fixed real test the adjoint of the contraction on complex data. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Filter
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 850000

theorem shift_real (z : UnitTorus) {u : UnitTorusL2} (h : unitTorusL2Conjugation u = u) :
    unitTorusL2Conjugation (torusTranslationIsometry z u) = torusTranslationIsometry z u := by
  have he := unitTorusL2Conjugation_coe u
  rw [h] at he
  have hp : MeasurePreserving (fun y : UnitTorus => y-z) volume volume := by
    simpa only [sub_eq_add_neg, MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-z))
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (torusTranslationIsometry z u),
    torusTranslationIsometry_coe z u,hp.quasiMeasurePreserving.ae he] with y hy hy' hy''
  rw [hy,hy']
  exact hy''.symm

def chart (z : UnitTorus) (L : ℝ) [Fact (0 < L)] : UnitTorusL2 →L[ℝ] EuclideanRealL2 :=
  (rareCenteredUnitRealification L).comp
    ((torusTranslationIsometry (-z)).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)

section
variable (z : UnitTorus) (L : ℝ) [Fact (0 < L)]

theorem chart_apply (u : UnitTorusL2) :
    chart z L u = rareCenteredUnitRealification L (torusTranslationIsometry (-z) u) := rfl

theorem chart_le (u : UnitTorusL2) : ‖chart z L u‖ ≤ ‖u‖ :=
  (rareCenteredUnitRealification_norm_le L _).trans_eq ((torusTranslationIsometry (-z)).norm_map u)

theorem chart_norm : ‖chart z L‖ ≤ 1 :=
  (chart z L).opNorm_le_bound zero_le_one fun u => (chart_le z L u).trans_eq (one_mul _).symm

theorem chart_norm_eq {u : UnitTorusL2} (hu : unitTorusL2Conjugation u = u) :
    ‖chart z L u‖ = ‖u‖ := by
  rw [chart_apply,rareCenteredUnitRealification_norm_eq L _ (shift_real _ hu),
    LinearIsometryEquiv.norm_map]

theorem chart_inner {u : UnitTorusL2} (hu : unitTorusL2Conjugation u = u) (v : UnitTorusL2) :
    ⟪chart z L u,chart z L v⟫_ℝ = (⟪u,v⟫_ℂ).re := by
  rw [chart_apply,chart_apply,rareCenteredUnitRealification_inner_left L _ _ (shift_real _ hu),
    LinearIsometryEquiv.inner_map_map]

theorem real_pair (u v : UnitTorusL2) : ⟪u,v⟫_ℝ = (⟪u,v⟫_ℂ).re := by
  have hb := norm_add_sq (𝕜 := ℂ) u v
  have hr := norm_add_sq (𝕜 := ℝ) u v
  change _ = _ + 2 * (⟪u,v⟫_ℂ).re + _ at hb
  change _ = _ + 2 * ⟪u,v⟫_ℝ + _ at hr
  linarith only [hb,hr]

theorem chart_lift (f : EuclideanRealL2) (u : UnitTorusL2) :
    (⟪(chart z L).adjoint f,u⟫_ℂ).re = ⟪f,chart z L u⟫_ℝ := by
  rw [← real_pair,ContinuousLinearMap.adjoint_inner_left]

theorem chart_exact {u : UnitTorusL2} (hu : unitTorusL2Conjugation u = u) :
    (chart z L).adjoint (chart z L u) = u := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,chart_inner z L hu,real_pair]

theorem chart_bounded (u : UnitTorusDomain) {M : ℝ}
    (hu : Screen.Supported u (testing (L⁻¹*M) z)) :
    (∫ x in (Metric.closedBall 0 M)ᶜ, (chart z L u x)^2) ≤ 0 := by
  let v := relocate (-z) u
  have hv : Screen.Supported v (testing (L⁻¹*M) 0) := by
    simpa only [v,add_neg_cancel] using (relocate_supported (-z) z _ u).mpr hu
  let F := (Metric.closedBall (0 : UnitTorus) (L⁻¹*M))ᶜ
  have hF : MeasurableSet F := Metric.isClosed_closedBall.measurableSet.compl
  have h₀ : restrictedTorusL2 F hF (v:UnitTorusL2) = 0 := by
    have hc : ⇑(restrictedTorusL2 F hF (v:UnitTorusL2)) =ᵐ[(volume : Measure UnitTorus)]
        F.indicator (v:UnitTorusL2) := MemLp.coeFn_toLp _
    apply Lp.ext
    filter_upwards [hc,hv,Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy hhy hy'
    rw [hy,hy']
    by_cases hz : y ∈ F
    · exact (Set.indicator_of_mem hz _).trans (hhy hz)
    · exact Set.indicator_of_not_mem hz _
  have hb := rareCentered_rescaling_tail_le L 1 (v:UnitTorusL2) M
  simp only [Complex.ofReal_one,one_smul] at hb
  rw [chart_apply,← relocate_coe]
  refine hb.trans_eq ?_
  change 1^2 * ‖restrictedTorusL2 F hF (v:UnitTorusL2)‖^2 = (0:ℝ)
  rw [h₀,norm_zero]
  norm_num

end

theorem weak_chart (z : ℕ → UnitTorus) (L : ℕ → ℝ) (hp : ∀ n, Fact (0 < L n))
    (u : ℕ → UnitTorusL2) (hu : ∀ n, ‖u n‖ ≤ 1) :
    ∃ (ρ : ℕ → ℕ) (e : EuclideanRealL2), StrictMono ρ ∧ ‖e‖ ≤ 1 ∧
      ∀ f, Tendsto (fun n => ⟪f,@chart (z (ρ n)) (L (ρ n)) (hp _) (u (ρ n))⟫_ℝ)
        atTop (𝓝 ⟪f,e⟫_ℝ) := by
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  obtain ⟨ρ,e,hρ,h⟩ := exists_weak_vector_family_subsequence_real (fun _ : Unit => (1:ℝ))
    (fun _ => zero_le_one) (fun _ n => @chart (z n) (L n) (hp n) (u n))
    (fun _ n => (@chart_le (z n) (L n) (hp n) _).trans (hu n))
  exact ⟨ρ,e (),hρ,h ()⟩

end Critical.Shield.Alarm

