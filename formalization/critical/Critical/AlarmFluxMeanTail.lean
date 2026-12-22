import Critical.AlarmFluxAverage
import Critical.AlarmFluxCell
import Critical.AlarmFluxMeanNearby

/-! A direct first-order estimate avoids the loss from passing to
high moments. It preserves an exponential bound at each jump. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

open scoped ComplexConjugate
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

open Trajectory.FirstContact.Contact

theorem first_error :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ],
    ∀ {t w E : ℝ}, 0 < w → 0 ≤ E →
    ∀ (ht : 0 < t) (V : Z → UnitTorusOperator), HeatBudget.Controlled V →
      (∀ x y, (∫ z, |envelopeAt (fun z => (w^2)⁻¹ • raw ht (V z)) id w x y z| ∂μ) ≤ E) →
      |∫ z, (⟪unitVector,V z unitVector⟫_ℂ).re ∂μ| ≤ D * E := by
  obtain ⟨D,hD,hh⟩ := exists_integral_physicalNonlinearWeight_le
  refine ⟨D,hD,?_⟩
  intro Z _ μ _ t w E hw he ht V hV h
  letI : Fact (0 < 1/w) := ⟨by positivity⟩
  obtain ⟨U,hu⟩ := hV.avg_exists μ
  let K := physicalHeatSmoothedKernel ht U
  have hc : Continuous K := continuous_physicalHeatSmoothedKernel ht U
  have he' : (∫ z, (⟪unitVector,V z unitVector⟫_ℂ).re ∂μ) = ∫ p, (K p).re ∂ρ := by
    rw [← averaged μ hV hu,show (∫ p, (K p).re ∂ρ) = _ from integral_re (hc.integrable_of_hasCompactSupport
      (μ := ρ) (HasCompactSupport.of_compactSpace _))]
    unfold K
    rw [integral_physicalHeatSmoothedKernel_eq_constant]
    rfl
  let W (p : UnitTorus × UnitTorus) := physicalNonlinearWeight w (dist p.1 p.2)
  have hi : Integrable W ρ :=
    (continuous_physicalNonlinearWeight_dist hw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hW : (∫ p, W p ∂ρ) ≤ D*w^4 := by
    rw [integral_prod W hi]
    refine (integral_mono hi.integral_prod_left (integrable_const _) (fun x => hh hw x)).trans_eq ?_
    rw [integral_const,measureReal_univ_eq_one,one_smul]
  rw [he',← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (E/w^4)) (.of_forall fun p => ?_)).trans ?_
  · obtain ⟨x,y⟩ := p
    have hh := h x y
    let B := w^4*(1+dist x y/w)^16
    have hb : 0 < B := by unfold B; positivity
    have eq (z : Z) : envelopeAt (fun z => (w^2)⁻¹ • raw ht (V z)) id w x y z =
        B*(physicalHeatSmoothedKernel ht (V z) (x,y)).re := by
      change w^6 * (1+dist x y/w)^16 * ((w^2)⁻¹ * (physicalHeatSmoothedKernel ht (V z) (x,y)).re) =
        B*_
      unfold B
      field_simp
      ring
    simp only [eq] at hh
    have hbnd := abs_integral_le_integral_abs.trans hh
    rw [integral_const_mul,abs_mul,abs_of_pos hb] at hbnd
    change ‖(physicalHeatSmoothedKernel ht U (x,y)).re‖ ≤ E/w^4 * physicalNonlinearWeight w (dist x y)
    rw [Real.norm_eq_abs,physicalHeatSmoothedKernel,averaged μ hV hu,
      physicalNonlinearWeight,← div_eq_mul_inv,div_div]
    exact (le_div_iff₀ hb).mpr ((mul_comm _ _).trans_le hbnd)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ E/w^4)).trans_eq
      (by field_simp; ring)

open Collar Scan
theorem jump_first (q : Seed.Plan β) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : Scan.Track v), v.p.Origin W φ L B → v.p.i.length = n →
    ∀ {j}, j < r.k → 2*Real.pi*crossRadius v.p.r j ≤ 1 →
    ∀ x y, (∫ z, |envelopeAt (changeAt r j) id (crossRadius v.p.r j) x y z| ∂supply P) ≤
      C * Real.exp (-(d*n)) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨A,b,hA,hb,hh⟩ := Mark.crossing_cost hd
  let d := min (β/4) b
  have hp := q.setup.beta
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨2*A,d,by positivity,hd',?_⟩
  filter_upwards [near_large hp,eventually_ge_atTop (1:ℝ)] with n he hn
  intro Ω _ P W φ m L B scope v r ho hlen j hj hπ x y
  let X := envelopeAt (changeAt r j) id (crossRadius v.p.r j) x y
  let E := nearby_event v.p j x (48*n)
  have hn' := zero_lt_one.trans_le hn
  have hj' := hj.trans_le r.prior
  have hj'' := hj'.trans v.inside
  let w := Real.exp (r.logRadius (j+1))
  have hw : 0 < w := Real.exp_pos _
  have hw' : w = crossRadius v.p.r j := Scan.jump_radius r hj
  have hu : w ≤ 1 := hw'.le.trans (Real.sqrt_le_one.mpr (v.p.r.unit _ hj''))
  have hπ' : 2*Real.pi*w ≤ 1 := by rw [hw']; exact hπ
  have hm : Measurable X :=
    (measurable_physicalKernelScaleEnvelope (hw.trans_eq hw') _ (change_measurable r ho hj)).comp
      (measurable_const.prodMk measurable_id)
  have hE : (supply P).real E ≤ Real.exp (-(d*n)) := by
    have hu := near_price ho hj' (by positivity : 0 < 48*n) x
    rw [hlen] at hu
    exact (hu.trans he).trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le)))
  have hx (z) : |X z| ≤ A ∧ (z ∉ E → |X z| ≤ A*Real.exp (-(d*n))) := by
    let u := r.medium ho hj (r.outgoing hj) z
    let v₀ := r.medium ho hj.le (r.incoming hj) z
    have he := r.medium_eq ho hj (r.outgoing hj) z
    have he' := r.medium_eq ho hj.le (r.incoming hj) z
    have hm : Decay.Prepared u.U w heatCost := by
      rw [show u.U = _ from he.1]
      exact ho.prepared (lt_of_le_of_lt hj' v.inside) z hw (r.interval (r.outgoing hj)).1
    have hm' : Decay.Prepared v₀.U w heatCost := by
      rw [show v₀.U = _ from he'.1]
      exact ho.prepared hj'' z hw (r.interval (r.incoming hj)).1
    obtain ⟨G,hG,hk,ha⟩ := ho.represent 0
    have h₀ := hh hw hu hπ' (Force.eighth (r.logRadius (j+1))) rfl hG hk ha u v₀ hm hm' x y
    have hX : X z = w^6*(1+dist x y/w)^16*
        (slot (Force.eighth (r.logRadius (j+1))) u (x,y) -
          slot (Force.eighth (r.logRadius (j+1))) v₀ (x,y)) := by
      unfold X envelopeAt physicalKernelScaleEnvelope joint
      rw [← hw']
      simp only [Function.comp_apply,id_eq,changeAt,sample,ContinuousMap.sub_apply,
        J_medium r ho hj (r.outgoing hj) z,
        J_medium r ho hj.le (r.incoming hj) z]
      rfl
    rw [hX]
    refine ⟨h₀.1,fun hz => (h₀.2 n hn' ?_).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le))) hA)⟩
    intro f hf
    rw [show u.U = _ from he.1,show v₀.U = _ from he'.1]
    rw [hw',← mul_assoc] at hf
    exact inactive_difference ho j x z hz f hf

  let μ := supply P
  let T := toMeasurable μ E
  let e := Real.exp (-(d*n))
  have ht : MeasurableSet T := measurableSet_toMeasurable μ E
  have ht' : μ.real T ≤ e := by unfold T; rw [measureReal_def,measure_toMeasurable]; exact hE
  have hi : Integrable (fun z => |X z|) μ :=
    (integrable_const A).mono' hm.abs.aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (hx z).1)
  let Y := T.indicator (fun _ => A)
  have hy : Integrable Y μ := (integrable_const _).indicator ht
  have hY (z) : |X z| ≤ A*e + Y z := by
    unfold Y
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]
      exact (hx z).1.trans (le_add_of_nonneg_left (mul_nonneg hA (Real.exp_nonneg _)))
    rw [indicator_of_not_mem hz,add_zero]
    exact (hx z).2 (fun h => hz (subset_toMeasurable _ _ h))
  refine (integral_mono hi ((integrable_const _).add hy) hY).trans ?_
  simp only [Pi.add_apply,integral_add (integrable_const _) hy,integral_const,
    measureReal_univ_eq_one,one_smul,Y,integral_indicator ht,setIntegral_const,smul_eq_mul]
  rw [one_mul,show (μ.restrict T).real univ = μ.real T by simp [Measure.real]]
  exact (add_le_add (le_refl (A*e)) (mul_le_mul_of_nonneg_right ht' hA)).trans_eq (by unfold e; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark


