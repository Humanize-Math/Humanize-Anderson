import PaperAlignment.ShapeAlarmMass

/-! Simultaneous control of the seed columns and every crossing. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmColumnStartN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c H J : ℝ} {p : Course (Space Ω) m} {j : ℕ}

local notation "σ" => 10*q.setup.δ

theorem Visit.Retained.segment_start_column_window
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B A : ℝ) (hmv : MovingProbes m) :
    ∃ M K E α : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ 0 ≤ E ∧ 0 < α ∧
    ∀ᶠ n : ℝ in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained)
      (_ : v.p.Origin W (segment φ ψ t₀ ht₀) L B) {c : ℝ}, v.p.Born W (segment φ ψ t₀ ht₀) L B c → n = v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt n ≤ A →
      StartColumn (supply P) (r.field 0 (r.logRadius 0)) (r.logRadius 0) n M K E α := by
  have hδ : 0 < σ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨κ,hk⟩ := slope hδ
  obtain ⟨C,γ,hc,hγ,hh⟩ := sample_cost
  let D := Vary.Gauge.Room.segmentD φ ψ
  have hD : 0 ≤ D := add_nonneg φ.exists_initialNoiseTest_scale.choose_spec.1 ψ.exists_initialNoiseTest_scale.choose_spec.1
  let α := sampleRate γ κ/8
  have hα : 0 < α := div_pos (sampleRate_pos hγ hk.1) (by norm_num)
  have ht : Tendsto (startWidth α) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (div_pos (by norm_num) hα)
  refine ⟨fourthPrice C γ σ κ A D,2*sampleSize C γ σ κ,
    sampleError C γ σ κ (startJet σ κ),α,fourthPrice_nonneg _ _ _ _ _ _,
    mul_nonneg zero_le_two (sampleSize_pos hc.le hδ _ _),
    sampleError_pos hc.le hδ (startJet_nonneg hδ _) _ _,hα,?_⟩
  filter_upwards [eventually_ge_atTop (2*Real.pi),eventually_ge_atTop (2*(max φ.radius ψ.radius+3)),
    ht.eventually (eventually_ge_atTop (12*(1+m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B)))] with n hπ hε hM
  intro t₀ ht₀ scope v r h c hb he hi hc'
  subst n
  let i := v.p.i
  have ha : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hu : i.ε*(2*(max φ.radius ψ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    linarith only [ha,hε]
  have hπ' : 2*Real.pi*Real.sqrt v.p.τ ≤ 1 := by
    have hu : 2*Real.pi*i.ε ≤ 1 := (le_div_iff₀ i.positive).mp (by linarith only [ha,hπ])
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hu
    rw [hb.time]
    exact Real.sqrt_le_iff.mpr ⟨i.positive.le,micro_sq_le h.start.hl h.start.hb i⟩
  have hj : 0 < v.p.r.k := lt_of_le_of_lt (Nat.zero_le _) v.inside
  have hpad := hb.padding hj (le_refl (8*m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B))
  have hτ : 0 < v.p.τ := v.p.r.start ▸ v.p.r.pos 0
  have hx : Real.exp (r.logRadius 0) = Real.sqrt v.p.τ := by
    rw [r.log_first,Real.exp_log (Real.sqrt_pos.mpr hτ)]
  refine hb.initial_column hmv hk (fun {_} hw hu hπ {_} hG => hh hw hu hπ hG)
    hj hπ' hD (Vary.Gauge.Room.segment_probe φ ψ ht₀ i hu) hi hc' ?_ ?_ hx
    (r.observable h (Nat.zero_le _) r.start_left)
    (r.experiment h (Nat.zero_le _) r.start_left)
  · exact lt_of_lt_of_le (by have := m.separation_pos (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B; positivity) hM
  · have hm := mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg v.p.τ)
    change Real.sqrt v.p.τ + m.padding (segment φ ψ t₀ ht₀) v.p.i v.p.r 0 ≤
      startWidth α v.p.i.length*Real.sqrt v.p.τ/12
    linarith only [hm,hpad]

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmColumnSeedsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained

theorem segment_seeds_window
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B A : ℝ) (hmv : MovingProbes m) :
    ∃ R : ℝ, 0 ≤ R ∧
    ∀ᶠ n : ℝ in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained)
      (_ : v.p.Origin W (segment φ ψ t₀ ht₀) L B) {c : ℝ}, v.p.Born W (segment φ ψ t₀ ht₀) L B c → n = v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt n ≤ A →
      let x := r.logRadius 0
      LocalizedCost x (R/fourthRoot n/Real.sqrt n) (r.pairKernel x 0 x) ∧
      volumeCost (r.cubicKernel x 0 x) ≤ radiusTime x * (R/fourthRoot n/n) := by
  obtain ⟨M,K,E,α,hm,hk,he,hα,h⟩ := segment_start_column_window W φ ψ m L B A hmv
  obtain ⟨C,d⟩ := spatial_cost (show 0 < α/64 by positivity)
  obtain ⟨J,hj,hu⟩ := localized_diagonal
  refine ⟨seedPrice J C (nearPrice M K E),seedPrice_nonneg (zero_le_one.trans hj)
    d.bound (nearPrice_nonneg hm hk he),?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with n h₀ hn
  intro t₀ ht₀ scope v r hv c hb hl hs hc
  obtain ⟨G,hG,_,ha⟩ := hv.reference 0
  exact project_seed (h₀ ht₀ r hv hb hl hs hc) hn hk he hα d hj (hu _)
    ((r.project_same hv (Nat.zero_le _) r.start_left _).1) v.p.a hG (by rw [ha]; rfl)

end Visit.Retained
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmColumnScheduleN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained

theorem segment_column_schedule {K E D α γ : ℝ}
    (hk : 1 ≤ K) (hE : 0 ≤ E) (hd : 0 < D) (hα : 0 < α) (hγ : α*D ≤ γ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → n = v.p.i.length → r.MixedSteps K E D α γ →
      (∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), |r.profile j x| ≤ 1) →
      (∑ l ∈ Finset.range r.k, r.pairCorrection l) ≤ 1/n^3 ∧
      (∑ l ∈ Finset.range r.k, r.cubicCorrection l) ≤ 1/n^3 := by
  obtain ⟨C,d⟩ := spatial_cost (show 0 < α/8 by positivity)
  filter_upwards [column_budget d.bound hk hE hd hα hγ q.setup.loss.pos.le] with n he
  intro t₀ ht₀ scope v r h h₀ hs hf
  subst n
  let n := v.p.i.length
  have hk' : 0 ≤ K := zero_le_one.trans hk
  let A := columnCost K α (D*n) (K*Real.exp (-(γ*n))) E
  let u := (C^2+12*C)*A
  have hA : 0 ≤ A := columnCost_nonneg (by positivity) hE
  have ht (l : ℕ) (hl : l < r.k) : r.pairCorrection l ≤ u ∧ r.cubicCorrection l ≤ u := by
    have hc : r.Change l (α/8) A := (hs l hl).change hk hα (by positivity) hE
    have h₁ := r.jump_anchored h hl d hc (hf _ hl _ (r.outgoing hl)) (hf _ hl.le _ (r.incoming hl))
    exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right
      (by linarith only [sq_nonneg C,d.bound] : 2*C ≤ C^2+12*C) hA),h₁.2⟩
  have hb : ∑ _l ∈ Finset.range r.k, u ≤ 1/n^3 := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact he _ ((Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
      (v.p.r.count.trans (mul_le_mul_of_nonneg_left h.start.low q.setup.loss.pos.le)))
  exact ⟨(Finset.sum_le_sum (fun l hl => (ht l (Finset.mem_range.mp hl)).1)).trans hb,
    (Finset.sum_le_sum (fun l hl => (ht l (Finset.mem_range.mp hl)).2)).trans hb⟩

end Visit.Retained
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmColumnInsertedN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c H J : ℝ} {p : Course (Space Ω) m} {j : ℕ}

namespace Visit.Retained

theorem segment_column_window
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m) :
    ∀ᶠ n : ℝ in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → n = v.p.i.length →
      (∀ j ≤ r.k, ∀ x ∈ Set.Icc (r.logRadius j) (r.logRadius (j+1)), |r.profile j x| ≤ 1) →
      (∑ l ∈ Finset.range r.k, r.pairCorrection l) ≤ 1/n^3 ∧
      (∑ l ∈ Finset.range r.k, r.cubicCorrection l) ≤ 1/n^3 := by
  obtain ⟨d⟩ := calibration q.setup (m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B)
  have ht := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta)))
  filter_upwards [segment_column_schedule d.lower d.bound d.positive d.rate d.scaled W φ ψ m L B,
    ht.eventually (eventually_ge_atTop (2*Real.pi))] with n he hπ
  intro t₀ ht₀ scope v r h h₀
  subst n
  exact he ht₀ r h rfl (r.mixed_steps h hmv d hπ)

end Visit.Retained
end Critical.Shield.Alarm
end
