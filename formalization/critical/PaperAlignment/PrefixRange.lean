import Critical.JointCellPulse

/-! The sparse correction has the same price uniformly on heat times
σw² to w²/4, with σ positive and fixed. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

private theorem halve_thermal {A w b R F : ℝ} (hb : 0 < b) (hw : 0 < w) (hA : 0 ≤ A)
    {x y : UnitTorus} (h : w^6*|F| ≤ A*edge b w x y)
    (h' : w^6*|F| ≤ A*Real.exp (-(b*R))) :
    |w^6*(1+dist x y/w)^16*F| ≤ A*loss (b/2)*Real.exp (-(b/2*R)) := by
  let d := dist x y/w
  have hh : w^6*|F| ≤ A*(edge (b/2) w x y*Real.exp (-(b/2*R))) := by
    unfold edge at *
    rw [← Real.exp_add]
    rcases le_total R d with hr|hr
    · exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by unfold d at hr; linarith only [mul_le_mul_of_nonneg_left hr hb.le])) hA)
    · exact h'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by unfold d at hr; linarith only [mul_le_mul_of_nonneg_left hr hb.le])) hA)
  have he := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (edge_polynomial (half_pos hb) hw x y) (Real.exp_nonneg _)) hA)
  have hd : 0 < (1+dist x y/w)^16 := by positivity
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ w^6*(1+dist x y/w)^16),mul_right_comm]
  refine (mul_le_mul_of_nonneg_right he hd.le).trans_eq ?_
  unfold physicalNonlinearWeight
  field_simp [hd.ne']
  ac_rfl

theorem crossing_thermal {σ δ : ℝ} (hσ : 0 < σ) (hd : 0 < δ) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {t : ℝ} (ht : 0 < t), σ*w^2 ≤ t → t ≤ w^2/4 →
    ∀ {d : Kinetic} {a : RealAxis.HeatSymbol} {G : KineticMatrix}
      (hG : matrixCube G (1/8)), d = matrixKinetic G hG → a = matrixHeat G hG →
    ∀ (p q : Medium a d (w^2) δ), Decay.Prepared p.U w heatCost → Decay.Prepared q.U w heatCost →
    ∀ (x y : UnitTorus),
      let Y := w^6*(1+dist x y/w)^16*(heat ht p (x,y) - heat ht q (x,y))
      |Y| ≤ B ∧ ∀ R : ℝ, 0 < R →
        (∀ f, Inside f x (48*(R*w)) → p.U f = q.U f) → |Y| ≤ B*Real.exp (-(b*R)) := by
  have ha := hσ
  have ht₀ : DiagonalTail σ (1/4) := diagonal_tail ha _
  obtain ⟨C,γ,_,hγ,hb⟩ := ht₀.sources ha
  obtain ⟨κ,hκ,hloc⟩ := matrix_localize hd (by unfold heatCost; positivity : 0 ≤ heatCost)
  let A := 2*entryCost δ C κ
  let b := min κ γ/64
  have hp : 0 < b := by unfold b; positivity
  have hA : 0 ≤ A := by unfold A entryCost; positivity
  refine ⟨A*loss (b/2),b/2,mul_nonneg hA (loss_nonneg _),half_pos hp,?_⟩
  intro w hw hu hπ t ht hlo hup d a G hG hd' ha' p q hp' hq' x y Y
  subst d a
  have h₀ := hlo
  have h₁ : t ≤ 1/4*w^2 := by linarith only [hup]
  have ht' : 4*t ≤ 1 := by linarith only [hup,pow_le_one₀ hw.le hu (n := 2)]
  have hsrc := hb hw hu hπ ht h₀ h₁ ht' hG
  have hl := hloc hw hu hπ hG p hp'
  have hr := hloc hw hu hπ hG q hq'
  have hh : w^6*|heat ht p (x,y)-heat ht q (x,y)| ≤ A*edge b w x y := by
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg hw.le 6)).trans ?_
    rw [mul_add]
    refine (add_le_add (off_diagonal hsrc hw hu hd hκ p hl x y)
      (off_diagonal hsrc hw hu hd hκ q hr x y)).trans_eq ?_
    unfold A edge b
    rw [neg_mul]
    ring
  constructor
  · have hh' := halve_thermal (R := 0) hp hw hA hh (by
      rw [mul_zero,neg_zero,Real.exp_zero,mul_one]
      exact hh.trans (mul_le_of_le_one_right hA (edge_le_one hp hw x y)))
    simpa only [mul_zero,neg_zero,Real.exp_zero,mul_one] using hh'
  intro R hR heq
  have hf : FormError (ham p) (ham q) (w^2) 0 (testing (48*(R*w)) x) := by
    intro f h
    have hu : ham p f = ham q f := by
      change (matrixKinetic G hG).D f + p.U f = (matrixKinetic G hG).D f + q.U f
      rw [heq _ h]
    rw [Screen.form,Screen.form,hu,sub_self,abs_zero,mul_zero,zero_mul]
  apply halve_thermal hp hw hA hh
  have hh' := Collar.difference (y := y) hsrc hw hu hd hκ p q hl hr hR le_rfl hf
  rw [mul_zero,add_zero] at hh'
  exact hh'.trans_eq (by unfold A b; ring_nf)



attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1650000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

def ThermalPrice {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (V : Z → UnitTorusOperator) (w N D σ : ℝ) :=
  ∀ {t : ℝ} (ht : 0 < t), σ*w^2 ≤ t → t ≤ w^2/4 →
    Source.Moments μ id (Source.raw ht ∘ V) w N D 0

theorem jump_thermal {σ : ℝ} (hσ : 0 < σ) (q : Seed.Plan β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope},
      v.p.Origin W φ L B → v.p.i.length = n →
      v.p.safe (supply P) v.j → 2*Real.pi*crossRadius v.p.r v.j ≤ 1 →
      Post v.p v.j (decision v) →
      ThermalPrice (supply P) (deltaField v) (Real.exp (decision v)) n C σ := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨A,b,hA,hb,hh⟩ := crossing_thermal hσ hd
  let d := min (β/4) b
  have hp := q.setup.beta
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨2*A/d,by positivity,?_⟩
  filter_upwards [near_large hp,eventually_ge_atTop (1:ℝ)] with n he hn
  intro Ω _ P W φ m L B scope v ho hlen hs hπ p t ht hlo hup x y l hl
  let w := Real.exp (decision v)
  let X := envelopeAt (Source.raw ht ∘ deltaField v) id w x y
  let E := nearby_event v.p v.j x (48*n)
  have hn' := zero_lt_one.trans_le hn
  have hw : 0 < w := Real.exp_pos _
  have hw' : w = crossRadius v.p.r v.j := decision_radius v
  have hu : w ≤ 1 := hw'.le.trans (Real.sqrt_le_one.mpr (v.p.r.unit _ v.inside))
  have hπ' : 2*Real.pi*w ≤ 1 := by rw [hw']; exact hπ
  have hm : Measurable X := by
    have hm' : Measurable (joint (Source.raw ht ∘ deltaField v)) :=
      Complex.continuous_re.measurable.comp
        (measurable_physicalHeatKernelField ht (deltaField v) (delta_meas ho p))
    exact (measurable_physicalKernelScaleEnvelope hw _ hm').comp
      (measurable_const.prodMk measurable_id)
  have hE : (supply P).real E ≤ Real.exp (-(d*n)) := by
    have hu := decision_price (v := v) ho hs (by positivity : 0 < 48*n) x
    rw [hlen] at hu
    exact (hu.trans he).trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le)))
  have hx (z) : |X z| ≤ A ∧ (z ∉ E → |X z| ≤ A*Real.exp (-(d*n))) := by
    let u := p.medium z
    let v₀ := (full v).medium ho (le_refl v.j) (at_decision v) z
    have he' := (full v).medium_eq ho (le_refl v.j) (at_decision v) z
    have hm' : Decay.Prepared v₀.U w heatCost := by
      rw [show v₀.U = _ from he'.1]
      exact ho.prepared v.inside z hw ((full v).interval (at_decision v)).1
    obtain ⟨G₀,hG,hk,ha⟩ := ho.represent 0
    have h₀ := hh hw hu hπ' ht hlo hup hG hk ha u v₀ (p.prepared z) hm' x y
    have hX : X z = w^6*(1+dist x y/w)^16*(heat ht u (x,y) - heat ht v₀ (x,y)) := by
      change w^6*(1+dist x y/w)^16*(physicalHeatSmoothedKernel ht (deltaField v z) (x,y)).re = _
      rw [deltaField,p.field ho z,show incoming v z = v₀.effective from he'.2.symm]
      simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right,
        Complex.sub_re]
      rfl
    rw [hX]
    refine ⟨h₀.1,fun hz => (h₀.2 n hn' ?_).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le))) hA)⟩
    intro f hf
    rw [show u.U = _ from p.potential z,show v₀.U = _ from he'.1]
    rw [hw',← mul_assoc] at hf
    exact inactive_difference ho v.j x z hz f hf
  exact rare_moment hA hd' hn hm (fun z => (hx z).1) hE (fun z => (hx z).2) hl 0

end Critical.Shield.Alarm.OffBall.Source
