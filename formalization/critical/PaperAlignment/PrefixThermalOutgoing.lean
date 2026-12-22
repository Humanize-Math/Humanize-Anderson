import PaperAlignment.PrefixThermalCross
import PaperAlignment.PrefixThermalRows
import Critical.PairPostJump

/-! Control the incoming and outgoing samples by the same rare-change event at the chosen width. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance thinOutgoingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan
private theorem difference_cross_σ {t : ℝ} (ht : 0 < t) (U V : UnitTorusOperator)
    (hu : ∀ f, unitTorusL2Conjugation (U f) = U (unitTorusL2Conjugation f))
    (hv : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f))
    (x y : UnitTorus) : ‖physicalHeatSmoothedKernel ht U (x,y) -
      physicalHeatSmoothedKernel ht V (x,y)‖ = |raw ht U (x,y) - raw ht V (x,y)| := by
  rw [← physicalHeatSmoothedKernel_real_of_conjugation ht U hu x y,
    ← physicalHeatSmoothedKernel_real_of_conjugation ht V hv x y,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rfl


theorem completed_slots_σ (q : Seed.Plan β) :
    ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope},
      v.p.Origin W φ L B → v.p.i.length = n →
      v.p.safe (supply P) v.j → 2*Real.pi*crossRadius v.p.r v.j ≤ 1 →
      Post v.p v.j (decision v) →
      let X := decision v
      Force.Changes_σ (supply P) (courseField v.p (v.j+1) X) (incoming v) X 2 (n^(-6:ℝ)) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨A,b,hA,hb,hh⟩ := peeled_crossing_σ hd
  let d := min (β/4) b
  have hp := q.setup.beta
  have hd' : 0 < d := by unfold d; positivity
  filter_upwards [near_large hp,eventually_ge_atTop (1:ℝ),
    reduce_exponential (B := 2*A) (show 0 < d/4 by positivity)] with n he hn hsmall
  intro Ω _ P W φ m L B scope v ho hlen hs hπ p X
  rintro ⟨x,y⟩
  let F := Force.windowSlot_σ (courseField v.p (v.j+1) X) X (x,y)
  let G := Force.windowSlot_σ (incoming v) X (x,y)
  let E := nearby_event v.p v.j x (48*n)
  have hn' := zero_lt_one.trans_le hn
  let w := Real.exp X
  have hw : 0 < w := Real.exp_pos _
  have hw' : w = crossRadius v.p.r v.j := decision_radius v
  have hu : w ≤ 1 := hw'.le.trans (Real.sqrt_le_one.mpr (v.p.r.unit _ v.inside))
  have hπ' : 2*Real.pi*w ≤ 1 := by rw [hw']; exact hπ
  have hm : Measurable F := Force.slot_meas_σ (p.measurable ho) X (x,y)
  have hg : Measurable G := Force.slot_meas_σ
    ((full v).measurable_field ho.regular (le_refl v.j) (at_decision v)) X (x,y)
  have hE : (supply P).real E ≤ Real.exp (-(d*n)) := by
    have hu := decision_price (v := v) ho hs (by positivity : 0 < 48*n) x
    rw [hlen] at hu
    exact (hu.trans he).trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le)))
  have hx (z) : w^6*‖(F-G) z‖ ≤ A ∧
      (z ∉ E → w^6*‖(F-G) z‖ ≤ A*Real.exp (-(d*n))) := by
    let u := p.medium z
    let v₀ := (full v).medium ho (le_refl v.j) (at_decision v) z
    have he' := (full v).medium_eq ho (le_refl v.j) (at_decision v) z
    have hm' : Decay.Prepared v₀.U w heatCost := by
      rw [show v₀.U = _ from he'.1]
      exact ho.prepared v.inside z hw ((full v).interval (at_decision v)).1
    obtain ⟨G₀,hG,hk,ha⟩ := ho.represent 0
    have h₀ := hh hw hu hπ' (Force.short_time X) rfl hG hk ha u v₀ (p.prepared z) hm' x y
    have hX : ‖(F-G) z‖ =
        |heat (Force.short_time X) u (x,y) - heat (Force.short_time X) v₀ (x,y)| := by
      change ‖physicalHeatSmoothedKernel (Force.short_time X) (courseField v.p (v.j+1) X z) (x,y) -
        physicalHeatSmoothedKernel (Force.short_time X) (incoming v z) (x,y)‖ = _
      rw [difference_cross_σ (Force.short_time X) (courseField v.p (v.j+1) X z) (incoming v z) (p.real ho z)
        (Scan.field_real (full v) ho (le_refl v.j) (at_decision v) z) x y,
        show courseField v.p (v.j+1) X z = u.effective from p.field ho z,
        show incoming v z = v₀.effective from he'.2.symm]
      rfl
    rw [hX]
    refine ⟨h₀.1,fun hz => (h₀.2 n hn' ?_).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le))) hA)⟩
    intro f hf
    rw [show u.U = _ from p.potential z,show v₀.U = _ from he'.1]
    rw [hw',← mul_assoc] at hf
    exact inactive_difference ho v.j x z hz f hf
  exact changes_of_rare (x := X) hA hd' hn' hsmall hE
    (hm.sub hg) (fun z => (hx z).1) (fun z => (hx z).2) (by decide) (by decide)

end Critical.Shield.Alarm.OffBall.Source
