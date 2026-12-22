import Critical.JointOffRare
import Critical.AlarmMaskTransfer

/-! The screened jump satisfies the source moment bound without
an additional rough estimate on either side of the change. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

def changeAt (r : v.Retained) (j : ℕ) (z : Space Ω) : Test :=
  let x := r.logRadius (j+1)
  raw (Force.eighth x) (r.field (j+1) x z) - raw (Force.eighth x) (r.field j x z)

theorem jump_radius (r : v.Retained) {j : ℕ} (hj : j < r.k) :
    Real.exp (r.logRadius (j+1)) = crossRadius v.p.r j := by
  rw [Visit.Retained.logRadius,if_pos (show j+1 ≤ r.k from hj),
    Real.exp_log (Real.sqrt_pos.mpr (v.p.r.pos _))]

theorem change_measurable (r : v.Retained) (ho : v.p.Origin W φ L B) {j : ℕ} (hj : j < r.k) :
    Measurable (joint (changeAt r j)) := by
  let x := r.logRadius (j+1)
  have he (k) (hk : k ≤ r.k) (hx : x ∈ Icc (r.logRadius k) (r.logRadius (k+1))) :
      Measurable (joint (raw (Force.eighth x) ∘ r.field k x)) :=
    Complex.continuous_re.measurable.comp (measurable_physicalHeatKernelField (Force.eighth x)
      (r.field k x) (r.measurable_field ho.regular hk hx))
  exact (he _ hj (r.outgoing hj)).sub (he _ hj.le (r.incoming hj))

theorem jump_moments (q : Seed.Plan β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : v.Retained), v.p.Origin W φ L B → v.p.i.length = n →
    ∀ {j}, j < r.k → 2*Real.pi*crossRadius v.p.r j ≤ 1 →
    ∀ k, Moments (supply P) id (changeAt r j) (crossRadius v.p.r j) n C k := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨A,b,hA,hb,hh⟩ := crossing_cost hd
  let d := min (β/4) b
  have hp := q.setup.beta
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨2*A/d,by positivity,?_⟩
  filter_upwards [near_large hp,eventually_ge_atTop (1:ℝ)] with n he hn
  intro Ω _ P W φ m L B scope v r ho hlen j hj hπ k x y p hp'
  let X := envelopeAt (changeAt r j) id (crossRadius v.p.r j) x y
  let E := nearby_event v.p j x (48*n)
  have hn' := zero_lt_one.trans_le hn
  have hj' := hj.trans_le r.prior
  have hj'' := hj'.trans v.inside
  let w := Real.exp (r.logRadius (j+1))
  have hw : 0 < w := Real.exp_pos _
  have hw' : w = crossRadius v.p.r j := jump_radius r hj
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
      exact ho.prepared (lt_of_le_of_lt hj' v.inside) z hw (interval m r hj (r.outgoing hj)).1
    have hm' : Decay.Prepared v₀.U w heatCost := by
      rw [show v₀.U = _ from he'.1]
      exact ho.prepared hj'' z hw (interval m r hj.le (r.incoming hj)).1
    obtain ⟨G,hG,hk,ha⟩ := ho.represent 0
    have h₀ := hh hw hu hπ' (Force.eighth (r.logRadius (j+1))) rfl hG hk ha u v₀ hm hm' x y
    have hX : X z = w^6*(1+dist x y/w)^16*
        (heat (Force.eighth (r.logRadius (j+1))) u (x,y) -
          heat (Force.eighth (r.logRadius (j+1))) v₀ (x,y)) := by
      unfold X envelopeAt physicalKernelScaleEnvelope joint
      rw [← hw']
      simp only [Function.comp_apply,id_eq,changeAt,ContinuousMap.sub_apply,
        show r.field (j+1) (r.logRadius (j+1)) z = u.effective from he.2.symm,
        show r.field j (r.logRadius (j+1)) z = v₀.effective from he'.2.symm]
      rfl
    rw [hX]
    refine ⟨h₀.1,fun hz => (h₀.2 n hn' ?_).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le))) hA)⟩
    intro f hf
    rw [show u.U = _ from he.1,show v₀.U = _ from he'.1]
    rw [hw',← mul_assoc] at hf
    exact inactive_difference ho j x z hz f hf
  exact rare_moment hA hd' hn hm (fun z => (hx z).1) hE (fun z => (hx z).2) hp' k

end Critical.Shield.Alarm.OffBall.Source
