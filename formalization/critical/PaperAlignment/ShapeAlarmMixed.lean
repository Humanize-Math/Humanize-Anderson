import PaperAlignment.ShapeAlarmThird

/-! Mixed anchors and their prefix cost along the profile segment. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixCubicLimitN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained}


theorem MixedThird.vary_smooth (hχ : OnSegment χ φ ψ) (h : VaryAnchors W χ L B step) (hr : Reference v)
    (ho : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop)
    (p : m.Profiles) {z₁ a f : ℝ} (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f)
    (hp : PointEstimates v f z₁ a) (hm : MixedThird step) :
    MixedSmooth step := by
  have hs (n : ℕ) : (v n).p.a.ω = matrixSymbol (hr.G n) := by rw [hr.symbol n]; rfl
  obtain ⟨G,ε,_,hε,hd⟩ := h.mass hχ ho hl hr.near hs hr.clock
  obtain ⟨_,H,hH,hh⟩ := h
  obtain ⟨F,hF,hg⟩ := hm
  obtain ⟨K,C,N,hK,_,hj⟩ := Mark.segment_slow (L := L) (B := B) W φ ψ m p hz₁ hu ha hf
  have hc : Tendsto (fun n => coefficient (hr.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hr.near).const_mul (2*Real.pi^2))
  obtain ⟨R,hR,ht⟩ := scalar_small
  let D := fun n => C * billJ (length v n)
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [mul_zero] using (billJ_small.comp hl).const_mul C
  refine ⟨_,cubicBudget_zero (1200/β) ((2/(10*q.setup.δ))^2) hF hH hD,?_⟩
  filter_upwards [hd,hh,hg,hp _ hK,hl.eventually_ge_atTop N,hl.eventually_ge_atTop 1,
    hc.eventually (le_mem_nhds (by nlinarith only [Real.two_le_pi] : 2 < 2*Real.pi^2)),
    hc.eventually (ge_mem_nhds (by nlinarith only [Real.pi_le_four,Real.pi_pos] :
      2*Real.pi^2 < 100)),
    hε.eventually (ge_mem_nhds (div_pos q.beta (by norm_num : (0:ℝ) < 2400))),
    (Visit.Retained.vary_cut_zero step ho hl).eventually (ge_mem_nhds hR)] with n hd' hh' hf' hp' hN h₁ ha' hb hε' ht'
  have hk := Visit.Retained.strength_clock (hr.clock n)
  have heq : coefficient (G n) = coefficient (hr.G n) := by
    apply (div_left_inj' (sq_pos_of_pos (v n).p.i.coupling_pos).ne').mp
    exact (Visit.Retained.strength_clock hd'.1).trans hk.symm
  obtain ⟨d,hcost⟩ := hd'.2
  rw [← heq] at hk ha' hb
  dsimp only at hf' ⊢
  intro j hj' x hx
  have hx' : x ∈ Icc ((step n).logRadius j) ((step n).logRadius (j+1)) := by
    rw [tick_same _ hj'.le,tick_same _ hj']
    exact Ioo_subset_Icc_self hx
  have hb' := (variance_control (step n) (ho n) d ha' hb hk hcost hε' hj' hx').1
  have hj'' := hj'.le.trans (step n).prior
  obtain ⟨tₛ,htₛ,heqξ⟩ := hχ n
  have hor := ho n
  rw [heqξ] at hor
  have he := hj htₛ hor hN (full (v n)) j hj'' x (Ioo_subset_Icc_self hx)
    (hp' j hj'' x (Ioo_subset_Icc_self hx))
  have hl' := hf' j hj' x hx
  have ht₀ := tick_same (step n) (Nat.zero_le _)
  rw [← ht₀] at hl'
  have hy := cubic_cost (step n) (ho n) h₁ (fun _ hy => ht _ (Mass.pos _) (hy.trans ht'))
    hh'.2 hj' hx' hb' he hl'
  dsimp only at hy
  rw [ht₀] at hy
  exact hy

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixLocalN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


theorem MixedAnchors.vary_of_local {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {step : ∀ n, (b n).Retained} (ho : ∀ n, (b n).p.Origin W (χ n) L B)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hc : ∀ᶠ n in atTop, MixedLocal (step n) (e n)) :
    MixedAnchors step := by
  have hv := he.const_mul 2
  rw [mul_zero] at hv
  refine ⟨_,hv,?_⟩
  filter_upwards [hc] with n hn
  exact ⟨mul_nonneg zero_le_two hn.positive,hn.mixed (ho n)⟩

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixSmoothN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained}


theorem MixedSmooth.vary_anchors (d : MixedSmooth step) (p : m.Profiles) (hmv : MovingProbes m)
    (hl : Tendsto (length v) atTop atTop) (r : Reference v)
    (hχ : OnSegment χ φ ψ) (a : VaryAnchors W χ L B step) (ho : ∀ n, (v n).p.Origin W (χ n) L B) :
    MixedAnchors step := by
  obtain ⟨A,u,hu,ha⟩ := a
  obtain ⟨e,he,hc⟩ := d
  obtain ⟨R,hR,hs⟩ := segment_seed_uniform W φ ψ m p hmv L B A
  have hj := segment_jump_uniform W φ ψ m p hmv L B
  let T := 5+4*(2/(10*q.setup.δ))^2
  have ht : 0 ≤ T := by unfold T; positivity
  let H (n : ℕ) := max (e n) (max (R/fourthRoot (length v n)) (T/length v n))
  have h₀ : Tendsto (fun n => R/fourthRoot (length v n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (fourthRoot_top.comp hl)
  have h₁ : Tendsto (fun n => T/length v n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hH : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self] using he.max (h₀.max h₁)
  have h₂ : Tendsto (fun n => coefficient (r.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have hh : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((hh.tendsto _).comp r.near).const_mul (2*Real.pi^2))
  refine MixedAnchors.vary_of_local ho hH ?_
  filter_upwards [hc,ha,hl.eventually hs,hl.eventually hj,hl.eventually (eventually_ge_atTop (1:ℝ)),
    hu.eventually (ge_mem_nhds zero_lt_one),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn hv h₃ h₄ hl' hg hf
  obtain ⟨c,hb,hm⟩ := hv.1
  have hp := (v n).p.i.length_pos
  obtain ⟨tₛ,htₛ,heqξ⟩ := hχ n
  have hor := ho n
  rw [heqξ] at hor hb
  have hi := Visit.Retained.strength_bound hb.origin hf.le (r.clock n)
  have hu' : T/length v n ≤ H n := le_max_of_le_right (le_max_right _ _)
  have hv' : R/fourthRoot (length v n) ≤ H n := le_max_of_le_right (le_max_left _ _)
  have he' : e n ≤ H n := le_max_left _ _
  refine ⟨(div_nonneg ht hp.le).trans hu',?_,?_,?_⟩
  · exact (h₃ htₛ (step n) hb.origin hb rfl hi hm hv.2 hg).trans
      (mul_le_mul_of_nonneg_left hv' (Mass.pos _).le)
  · refine (h₄ htₛ (step n) hb.origin rfl hv.2 hg).trans ?_
    change T / length v n ^ 3 ≤ H n / length v n
    rw [show T / length v n^3 = T / length v n / length v n / length v n by ring]
    exact div_le_div_of_nonneg_right ((div_le_self (div_nonneg ht hp.le) hl').trans hu') hp.le
  intro l hj x hx
  exact (hn l hj x hx).trans (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right he' hp.le)
      (mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le)) (Mass.pos _).le)

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxIntegralN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {step : ∀ n, (v n).Retained}

theorem vary_anchored_random (hχ : OnSegment χ φ ψ) (h : VaryAnchors W χ L B step) (hr : Reference v)
    (ho : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop) :
    ∃ H : ℕ → ℝ, Tendsto H atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ H n ∧
      (step n).RandomTerms (coefficient (hr.G n)) (H n) := by
  obtain ⟨_,e,he,hc⟩ := h
  have hs (n : ℕ) : (v n).p.a.ω = matrixSymbol (hr.G n) := by rw [hr.symbol n]; rfl
  obtain ⟨d,hd,h₀⟩ := Visit.Retained.vary_matched_uniform step ho hl hr.near (.of_forall hs)
  let H := fun n => max (max (32*e n) (d n)) (max (1/length v n) (Mass.rate 2 0 (length v n)))
  have ht : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self,Function.comp_def,one_div,mul_zero] using
      (((he.const_mul 32).max hd).max (hl.inv_tendsto_atTop.max ((Mass.rate_zero 2 0).comp hl)))
  have hu := ht.const_mul 12
  rw [mul_zero] at hu
  have hv := hu.const_mul (meanScale q.setup.loss.K (1200/β))
  rw [mul_zero] at hv
  obtain ⟨R,hR,ht'⟩ := scalar_small
  refine ⟨_,hv,?_⟩
  filter_upwards [hc,h₀,Visit.Retained.vary_cut_small step ho hl,
    hu.eventually (ge_mem_nhds zero_lt_one),Visit.Retained.vary_notch_uniform step hχ ho hl,
    (Visit.Retained.vary_cut_zero step ho hl).eventually (ge_mem_nhds hR)] with n hn hd' h₁ h₂ h₃ h₄
  have hh : 32*e n ≤ H n := (le_max_left _ _).trans (le_max_left _ _)
  have he' : d n ≤ H n := (le_max_right _ _).trans (le_max_left _ _)
  have hp := hd'.1.trans he'
  have ha := (hn.2.tensors (ho n) (fun _ hy => ht' _ (Mass.pos _) (hy.trans h₄))).mono hh
  have hm : (step n).Matched (coefficient (hr.G n)) (H n) :=
    ⟨hd'.2.1,fun x hx => (hd'.2.2 x hx).trans he'⟩
  have hj : (step n).Notches (H n) :=
    h₃ hp h₂ ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) ha
  have hk := meanScale_lower q.setup.loss.pos.le (div_nonneg (by norm_num : (0:ℝ) ≤ 1200) q.beta.le)
  exact ⟨mul_nonneg (zero_le_one.trans hk) (by positivity),ha.random (ho n) hp h₂ hm hj h₁⟩

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixLimitN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}

  {step : ∀ n, (v n).Retained}


theorem vary_prefix_limit (hχ : OnSegment χ φ ψ) (h : VaryAnchors W χ L B step) (hr : Reference v)
    (ho : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop)
    (hm : MixedAnchors step) :
    Tendsto (fun n => previousCost (v n) (step n).k) atTop (𝓝 0) := by
  have hs (n : ℕ) : (v n).p.a.ω = matrixSymbol (hr.G n) := by rw [hr.symbol n]; rfl
  obtain ⟨G,ε,_,hε,hd⟩ := h.mass hχ ho hl hr.near hs hr.clock
  obtain ⟨H,hH,hh⟩ := vary_anchored_random hχ h hr ho hl
  obtain ⟨F,hF,hf⟩ := hm
  obtain ⟨E,hE,he⟩ := Visit.Retained.vary_edge_uniform step ho hl hr.near (.of_forall hs)
  have hc : Tendsto (fun n => coefficient (hr.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hr.near).const_mul (2*Real.pi^2))
  have hu := (clockCharge_zero q hF hH hE hε).const_mul 4
  rw [mul_zero] at hu
  obtain ⟨R,hR,ht⟩ := scalar_small
  refine squeeze_zero' (.of_forall fun n => Finset.sum_nonneg
    (fun j hj => cost_nonneg ((Finset.mem_range.mp hj).le.trans (step n).prior))) ?_ hu
  filter_upwards [hd,hh,hf,he,
    hc.eventually (le_mem_nhds (by nlinarith only [Real.two_le_pi] : 2 < 2*Real.pi^2)),
    hc.eventually (ge_mem_nhds (by nlinarith only [Real.pi_le_four,Real.pi_pos] :
      2*Real.pi^2 < 100)),
    hε.eventually (ge_mem_nhds (div_pos q.beta (by norm_num : (0:ℝ) < 2400))),
    (Visit.Retained.vary_cut_zero step ho hl).eventually (ge_mem_nhds hR)] with n hd' hh' hf' he' ha hb hε' ht'
  have hn := (v n).p.i.length_pos
  have hk := Visit.Retained.strength_clock (hr.clock n)
  have heq : coefficient (G n) = coefficient (hr.G n) := by
    apply (div_left_inj' (sq_pos_of_pos (v n).p.i.coupling_pos).ne').mp
    exact (Visit.Retained.strength_clock hd'.1).trans hk.symm
  obtain ⟨d,hcost⟩ := hd'.2
  have h₀ : 0 ≤ ε n := (mul_nonneg hn.le d.run.nonneg).trans hcost
  have h₁ := hf'.1
  have h₂ := hh'.1
  have h₃ := he'.1
  have hβ := q.beta
  refine integrate_prefix (step n) (ho n) d (by unfold clockCharge; positivity) ?_
  have hmean := hh'.2
  have hedges := he'.2
  rw [← heq] at hmean hedges hk ha hb
  intro j hj x hx
  exact prefix_clockCharge (step n) (ho n) d ha hb hk hcost hε' hmean hf'.2 h₃ hedges
    (fun _ hy => ht _ (Mass.pos _) (hy.trans ht')) hj hx

end Critical.Shield.Alarm.OffBall.Source.Mark
end
