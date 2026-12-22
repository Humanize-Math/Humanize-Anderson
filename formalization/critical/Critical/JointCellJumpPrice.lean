import Critical.JointCellCross
import Critical.JointCellEstimate
import Critical.PairPostJump

/-! Any completed decision, including the last one, has an
exponentially rare neighbourhood of potentially large changes. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance cellJumpPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1650000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2


def deltaField (v : Visit (law P : Measure (Space Ω)) scope) (ω : Space Ω) :=
  courseField v.p (v.j+1) (decision v) ω - incoming v ω

theorem delta_meas (ho : v.p.Origin W φ L B) (p : Post v.p v.j (decision v))
    (f : UnitTorusL2) : Measurable (fun ω => deltaField v ω f) :=
  (p.measurable ho f).sub
    ((full v).measurable_field ho.regular (le_refl v.j) (at_decision v) f)

theorem jump_price (q : Seed.Plan β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope},
      v.p.Origin W φ L B → v.p.i.length = n →
      v.p.safe (supply P) v.j → 2*Real.pi*crossRadius v.p.r v.j ≤ 1 →
      Post v.p v.j (decision v) → ∀ k,
      PointCut.PointPrice (supply P) (deltaField v) (Real.exp (decision v)) n C k := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨A,b,hA,hb,hh⟩ := crossing_range hd
  let d := min (β/4) b
  have hp := q.setup.beta
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨2*A/d,by positivity,?_⟩
  filter_upwards [near_large hp,eventually_ge_atTop (1:ℝ)] with n he hn
  intro Ω _ P W φ m L B scope v ho hlen hs hπ p k t ht hlo hup x y l hl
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
  exact rare_moment hA hd' hn hm (fun z => (hx z).1) hE (fun z => (hx z).2) hl k

end Critical.Shield.Alarm.OffBall.Source
