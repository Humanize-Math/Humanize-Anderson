import PaperAlignment.PrefixMarkPost

/-! Control the heat-smoothed jump at the last decision, without assuming
a safe trajectory after that decision. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance postMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

open Trajectory.FirstContact.Contact
attribute [local instance] Critical.fourier_separable

theorem last_jump_moments (q : Seed.Plan β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}, v.p.Origin W φ L B → v.p.i.length = n →
    v.p.safe (supply P) v.j → 2*Real.pi*crossRadius v.p.r v.j ≤ 1 →
    Post v.p v.j (decision v) →
    let r := full v
    let j := v.j
    Moments (supply P) id (changeAt r j) (crossRadius v.p.r j) n C (1/Real.sqrt n) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨A,b,hA,hb,hh⟩ := Mark.crossing_cost hd
  let d := min (β/4) b
  have hp := q.setup.beta
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨A+2*A/d,by positivity,?_⟩
  filter_upwards [near_large hp,eventually_ge_atTop (1:ℝ)] with n he hn
  intro Ω _ P W φ m L B scope v ho hlen hs hπ post r j x y p hp'
  let X := envelopeAt (changeAt r j) id (crossRadius v.p.r j) x y
  let E := nearby_event v.p j x (48*n)
  have hn' := zero_lt_one.trans_le hn
  let w := Real.exp (r.logRadius (j+1))
  have hw : 0 < w := Real.exp_pos _
  have hw' : w = crossRadius v.p.r j := decision_radius v
  have hu : w ≤ 1 := hw'.le.trans (Real.sqrt_le_one.mpr (v.p.r.unit _ v.inside))
  have hπ' : 2*Real.pi*w ≤ 1 := by rw [hw']; exact hπ
  have hm : Measurable X :=
    (measurable_physicalKernelScaleEnvelope (hw.trans_eq hw') _ (outgoing_change_meas ho post)).comp
      (measurable_const.prodMk measurable_id)
  have hE : (supply P).real E ≤ Real.exp (-(d*n)) := by
    have hu := decision_price (v := v) ho hs (by positivity : 0 < 48*n) x
    rw [hlen] at hu
    exact (hu.trans he).trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le)))
  have hx (z) : |X z| ≤ A ∧ (z ∉ E → |X z| ≤ A*Real.exp (-(d*n))) := by
    let u := post.medium z
    let v₀ := (full v).medium ho (le_refl v.j) (at_decision v) z
    have he' := (full v).medium_eq ho (le_refl v.j) (at_decision v) z
    have hm' : Decay.Prepared v₀.U w heatCost := by
      rw [show v₀.U = _ from he'.1]
      exact ho.prepared v.inside z hw ((full v).interval (at_decision v)).1
    obtain ⟨G,hG,hk,ha⟩ := ho.represent 0
    have h₀ := hh hw hu hπ' (Force.eighth (r.logRadius (j+1))) rfl hG hk ha u v₀ (post.prepared z) hm' x y
    have hX : X z = w^6*(1+dist x y/w)^16*
        (slot (Force.eighth (r.logRadius (j+1))) u (x,y) -
          slot (Force.eighth (r.logRadius (j+1))) v₀ (x,y)) := by
      unfold X envelopeAt physicalKernelScaleEnvelope joint
      rw [← hw']
      simp only [Function.comp_apply,id_eq,changeAt,sample,ContinuousMap.sub_apply,
        show J r (j+1) (r.logRadius (j+1)) z = product u from outgoing_product ho post z,
        show J r j (r.logRadius (j+1)) z = product v₀ from
          J_medium (full v) ho (le_refl v.j) (at_decision v) z]
      rfl
    rw [hX]
    refine ⟨h₀.1,fun hz => (h₀.2 n hn' ?_).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le))) hA)⟩
    intro f hf
    rw [show u.U = _ from post.potential z,show v₀.U = _ from he'.1]
    rw [hw',← mul_assoc] at hf
    exact inactive_difference ho j x z hz f hf
  exact rare hA hd' hn hm (fun z => (hx z).1) hE (fun z => (hx z).2) hp'

end Critical.Shield.Alarm.OffBall.Source.Mark
