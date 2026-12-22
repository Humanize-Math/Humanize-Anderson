import Critical.AlarmScaleJumps
/-! Keep the exponential gain from the exceptional event.  Use
exp(a n) as an auxiliary scale for spatial integration, independently
of the length n used for uniform bounds on the actual fields. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance measurementJumpsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 350000

private theorem difference_raw {t : ℝ} (ht : 0 < t) (U V : UnitTorusOperator)
    (hu : ∀ f, unitTorusL2Conjugation (U f) = U (unitTorusL2Conjugation f))
    (hv : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f))
    (x y : UnitTorus) : ‖physicalHeatSmoothedKernel ht U (x,y) -
      physicalHeatSmoothedKernel ht V (x,y)‖ = |raw ht U (x,y) - raw ht V (x,y)| := by
  rw [← physicalHeatSmoothedKernel_real_of_conjugation ht U hu x y,
    ← physicalHeatSmoothedKernel_real_of_conjugation ht V hv x y,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rfl


theorem price_gain {d : ℝ} (hd : 0 < d) (A : ℝ) :
    ∀ᶠ n : ℝ in atTop, A*Real.exp (-(d/4*n)) ≤ (Real.exp (d/48*n))^(-6:ℝ) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) (d/8)
    (by positivity)).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with n hn
  simp only [Real.rpow_zero,one_mul] at hn
  rw [← Real.exp_mul,show -(d/4*n) = -(d/8)*n + (d/48*n)*(-6) by ring,Real.exp_add,
    ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hn

theorem changes_of_gain {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {A c x N R : ℝ} (ha : 0 ≤ A) (hc : 0 < c) (hn : 0 < N) (hr : 0 < R)
    (he : 2*A*Real.exp (-(c/4*N)) ≤ R^(-6:ℝ)) {E : Set Z} (hE : μ.real E ≤ Real.exp (-(c*N)))
    {U : Z → ℂ} (hm : Measurable U) (hu : ∀ z, (Real.exp x)^6*‖U z‖ ≤ A)
    (hv : ∀ z, z ∉ E → (Real.exp x)^6*‖U z‖ ≤ A*Real.exp (-(c*N)))
    {n : ℕ} (h₁ : 0 < n) (h₂ : n ≤ 4) :
    eLpNorm U n μ ≤ ENNReal.ofReal (R^(-6:ℝ)/(Real.exp x)^6) := by
  have heq : c*N/R*R = c*N := div_mul_cancel₀ _ hr.ne'
  apply changes_of_rare (x:=x) (c:=c*N/R) (E:=E) ha (by positivity) hr _ _ hm hu _ h₁ h₂
  · rw [show c*N/R/4*R = c/4*N by linarith only [heq]]
    exact he
  · rw [heq]
    exact hE
  · rw [heq]
    exact hv

theorem jump_slots_gain {β : ℝ} (q : Seed.Plan β) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : v.Retained), v.p.Origin W φ L B → v.p.i.length = n →
    ∀ {j}, j < r.k → 2*Real.pi*crossRadius v.p.r j ≤ 1 →
    ∀ {l : ℕ}, 0 < l → l ≤ 4 →
      let X := r.logRadius (j+1)
      Force.Changes (supply P) (r.field (j+1) X) (r.field j X) X l ((Real.exp (a*n))^(-6:ℝ)) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨A,b,hA,hb,hh⟩ := peeled_crossing hd
  let d := min (β/4) b
  have hp := q.setup.beta
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨d/48,by positivity,?_⟩
  filter_upwards [near_large hp,eventually_ge_atTop (1:ℝ),
    price_gain hd' (2*A)] with n he hn hsmall
  intro Ω _ P W φ m L B scope v r ho hlen j hj hπ l hl hl' X
  rintro ⟨x,y⟩
  let F (i : ℕ) := Force.windowSlot (r.field i X) X (x,y)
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
    Force.slot_meas (r.measurable_field ho.regular hk hx) X (x,y)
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
      exact ho.prepared (lt_of_le_of_lt hj' v.inside) z hw (interval m r hj (r.outgoing hj)).1
    have hm' : Decay.Prepared v₀.U w heatCost := by
      rw [show v₀.U = _ from he'.1]
      exact ho.prepared hj'' z hw (interval m r hj.le (r.incoming hj)).1
    obtain ⟨G,hG,hk,ha⟩ := ho.represent 0
    have h₀ := hh hw hu hπ' (Force.peeling X) rfl hG hk ha u v₀ hm hm' x y
    have hX : ‖(F (j+1)-F j) z‖ =
        |heat (Force.peeling X) u (x,y) - heat (Force.peeling X) v₀ (x,y)| := by
      change ‖physicalHeatSmoothedKernel (Force.peeling X) (r.field (j+1) X z) (x,y) -
        physicalHeatSmoothedKernel (Force.peeling X) (r.field j X z) (x,y)‖ = _
      rw [difference_raw _ _ _ (field_real r ho hj (r.outgoing hj) z)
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
  exact changes_of_gain (x := X) hA hd' hn' (Real.exp_pos _) hsmall hE
    ((hm _ hj (r.outgoing hj)).sub (hm _ hj.le (r.incoming hj)))
    (fun z => (hx z).1) (fun z => (hx z).2) hl hl'

end Critical.Shield.Alarm.OffBall.Source
