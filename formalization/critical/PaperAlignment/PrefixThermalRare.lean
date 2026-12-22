import PaperAlignment.PrefixThermalCross
import PaperAlignment.PrefixThermalRows
import Critical.PairPrefixTapes

/-! Rare-change estimates for every tested slot on a full track. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance thinRareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

private theorem difference_raw_σ {t : ℝ} (ht : 0 < t) (U V : UnitTorusOperator)
    (hu : ∀ f, unitTorusL2Conjugation (U f) = U (unitTorusL2Conjugation f))
    (hv : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f))
    (x y : UnitTorus) : ‖physicalHeatSmoothedKernel ht U (x,y) -
      physicalHeatSmoothedKernel ht V (x,y)‖ = |raw ht U (x,y) - raw ht V (x,y)| := by
  rw [← physicalHeatSmoothedKernel_real_of_conjugation ht U hu x y,
    ← physicalHeatSmoothedKernel_real_of_conjugation ht V hv x y,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem jump_slots_σ {β : ℝ} (q : Seed.Plan β) :
    ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : Track v), v.p.Origin W φ L B → v.p.i.length = n →
    ∀ {j}, j < r.k → 2*Real.pi*crossRadius v.p.r j ≤ 1 →
    ∀ {l : ℕ}, 0 < l → l ≤ 4 →
      let X := r.logRadius (j+1)
      Force.Changes_σ (supply P) (r.field (j+1) X) (r.field j X) X l (n^(-6:ℝ)) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨A,b,hA,hb,hh⟩ := peeled_crossing_σ hd
  let d := min (β/4) b
  have hp := q.setup.beta
  have hd' : 0 < d := by unfold d; positivity
  filter_upwards [near_large hp,eventually_ge_atTop (1:ℝ),
    reduce_exponential (B := 2*A) (show 0 < d/4 by positivity)] with n he hn hsmall
  intro Ω _ P W φ m L B scope v r ho hlen j hj hπ l hl hl' X
  rintro ⟨x,y⟩
  let F (i : ℕ) := Force.windowSlot_σ (r.field i X) X (x,y)
  let E := nearby_event v.p j x (48*n)
  have hn' := zero_lt_one.trans_le hn
  have hj' := hj.trans_le r.prior
  have hj'' := hj'.trans v.inside
  let w := Real.exp X
  have hw : 0 < w := Real.exp_pos _
  have hw' : w = crossRadius v.p.r j := jump_radius r hj
  have hu : w ≤ 1 := hw'.le.trans (Real.sqrt_le_one.mpr (v.p.r.unit _ hj''))
  have hπ' : 2*Real.pi*w ≤ 1 := by rw [hw']; exact hπ
  have hm (k) (hk : k ≤ r.k) (hx : X ∈ Icc (r.logRadius k) (r.logRadius (k+1))) :
      Measurable (F k) :=
    Force.slot_meas_σ (r.measurable_field ho.regular hk hx) X (x,y)
  have hE : (supply P).real E ≤ Real.exp (-(d*n)) := by
    have hu := near_price ho hj' (by positivity : 0 < 48*n) x
    rw [hlen] at hu
    exact (hu.trans he).trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le)))
  have hx (z) : w^6*‖(F (j+1)-F j) z‖ ≤ A ∧
      (z ∉ E → w^6*‖(F (j+1)-F j) z‖ ≤ A*Real.exp (-(d*n))) := by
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
    have h₀ := hh hw hu hπ' (Force.short_time X) rfl hG hk ha u v₀ hm hm' x y
    have hX : ‖(F (j+1)-F j) z‖ =
        |heat (Force.short_time X) u (x,y) - heat (Force.short_time X) v₀ (x,y)| := by
      change ‖physicalHeatSmoothedKernel (Force.short_time X) (r.field (j+1) X z) (x,y) -
        physicalHeatSmoothedKernel (Force.short_time X) (r.field j X z) (x,y)‖ = _
      rw [difference_raw_σ _ _ _ (field_real r ho hj (r.outgoing hj) z)
        (field_real r ho hj.le (r.incoming hj) z) x y,
        show r.field (j+1) X z = u.effective from he.2.symm,
        show r.field j X z = v₀.effective from he'.2.symm]
      rfl
    rw [hX]
    refine ⟨h₀.1,fun hz => (h₀.2 n hn' ?_).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le))) hA)⟩
    intro f hf
    rw [show u.U = _ from he.1,show v₀.U = _ from he'.1]
    rw [hw',← mul_assoc] at hf
    exact inactive_difference ho j x z hz f hf
  exact changes_of_rare (x := X) hA hd' hn' hsmall hE
    ((hm _ hj (r.outgoing hj)).sub (hm _ hj.le (r.incoming hj)))
    (fun z => (hx z).1) (fun z => (hx z).2) hl hl'


end Critical.Shield.Alarm.OffBall.Source.Scan
