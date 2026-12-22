import Critical.AlarmFluxRead
import Critical.AlarmFluxCrossing
import Critical.AlarmFluxRare

/-! A marked jump uses the two actual inverses on the common tape.
Only activation probabilities strictly before the visited step enter. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


theorem J_medium (r : Scan.Track v) (ho : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
    J r j x z = product (r.medium ho hj hx z) := by
  let p := Classical.choice (r.exists_field ho.regular hj hx z)
  have he := (r.medium_eq ho hj hx z).1
  have hh := snapshot_inverse (v.p.pre j) _ (Visit.Retained.fixed_ref ho j) he
  rw [J_eq r ho p,product,← he,p.eqn.unique hh]

theorem J_meas (r : Scan.Track v) (ho : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (u : UnitTorusL2) :
    Measurable (fun z => J r j x z u) := by
  simp_rw [J_medium r ho hj hx]
  exact product_measurable (v.p.pre j) _ (Visit.Retained.fixed_ref ho j)
    (fun z => (r.medium_eq ho hj hx z).1) u

theorem change_measurable (r : Scan.Track v) (ho : v.p.Origin W φ L B) {j : ℕ} (hj : j < r.k) :
    Measurable (joint (changeAt r j)) := by
  let x := r.logRadius (j+1)
  have he (k) (hk : k ≤ r.k) (hx : x ∈ Icc (r.logRadius k) (r.logRadius (k+1))) :
      Measurable (joint (sample (Force.eighth x) r k x)) :=
    measurable_const.mul (Complex.continuous_re.measurable.comp
      (measurable_physicalHeatKernelField (Force.eighth x) (J r k x) (J_meas r ho hk hx)))
  exact (he _ hj (r.outgoing hj)).sub (he _ hj.le (r.incoming hj))

theorem jump_moments (q : Seed.Plan β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : Scan.Track v), v.p.Origin W φ L B → v.p.i.length = n →
    ∀ {j}, j < r.k → 2*Real.pi*crossRadius v.p.r j ≤ 1 →
    Moments (supply P) id (changeAt r j) (crossRadius v.p.r j) n C (1/Real.sqrt n) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨A,b,hA,hb,hh⟩ := Mark.crossing_cost hd
  let d := min (β/4) b
  have hp := q.setup.beta
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨A+2*A/d,by positivity,?_⟩
  filter_upwards [near_large hp,eventually_ge_atTop (1:ℝ)] with n he hn
  intro Ω _ P W φ m L B scope v r ho hlen j hj hπ x y p hp'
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
  exact rare hA hd' hn hm (fun z => (hx z).1) hE (fun z => (hx z).2) hp'

end Critical.Shield.Alarm.OffBall.Source.Mark

