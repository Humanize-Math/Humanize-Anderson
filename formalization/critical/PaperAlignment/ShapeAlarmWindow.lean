import PaperAlignment.ShapeAlarmVisits
import PaperAlignment.ShapeChordWaveChecks
import PaperAlignment.ShapePatches

/-! Initial and later windows with constants independent of the interpolation parameter. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmMassBaseWindowN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c A K : ℝ}


theorem Visit.Retained.vary_initial_window
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B A : ℝ) :
    ∃ K₀ : ℝ, ∀ᶠ n : ℝ in atTop, ∀ {ξ : UnitTorusMollifier}, (∃ t : ℝ, ∃ ht : t ∈ Set.Icc (0:ℝ) 1, ξ = segment φ ψ t ht) →
      ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained)
      (h : v.p.Origin W ξ L B) {c : ℝ}, v.p.Born W ξ L B c → n = v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt n ≤ A →
      ∀ {K : ℝ}, K₀ ≤ K → ∀ {l : ℕ}, 4 ≤ l → r.First h (Mass.rate K l n/n) := by
  have hd : 0 < 10*q.setup.δ := by have := q.setup.pos; positivity
  obtain ⟨κ,hk⟩ := slope hd
  let D := Vary.Gauge.Room.segmentD φ ψ
  have hD : 0 ≤ D := add_nonneg φ.exists_initialNoiseTest_scale.choose_spec.1 ψ.exists_initialNoiseTest_scale.choose_spec.1
  have ht : Tendsto (logWindow κ) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (div_pos (by norm_num) hk.1)
  refine ⟨initialConstant B (10*q.setup.δ) κ A D,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*Real.pi),
    eventually_ge_atTop (2*(max φ.radius ψ.radius+3)),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (1:ℝ)),ht.eventually (eventually_ge_atTop (8:ℝ)),
    ht.eventually (eventually_ge_atTop (8*m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B))]
    with n hn hπ hε hlog hH hM
  intro ξ hξ scope v r h c hb he hi hc K hK l hl
  obtain ⟨t₀,ht₀,rfl⟩ := hξ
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
  obtain ⟨b,hb'⟩ := r.initial_charge h hb hk hπ' (Vary.Gauge.Room.segment_probe φ ψ ht₀ i hu)
    hH (hb.padding (lt_of_le_of_lt (Nat.zero_le _) v.inside) hM)
  rw [hb.time] at hb'
  refine ⟨b,1/Real.sqrt i.length,one_div_pos.mpr (Real.sqrt_pos.mpr i.length_pos),?_⟩
  have hp : 0 ≤ firstPrice (v := v) B := by unfold firstPrice Mass.price; positivity
  have he' := (mul_le_mul_of_nonneg_left hb' (sq_nonneg i.length)).trans
    (base_bound hd hk.1 h.start.hl h.start.hb hD hi hlog hc)
  exact base_charge hn hlog i.coupling_pos.le hi (clip_bound hn hi h.start.high B) he'
    hp (integral_nonneg (fun _ => sq_nonneg _)) hK hl

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmMassJumpWindowN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) (L B : ℝ)

theorem vary_jump_window :
    ∀ᶠ n : ℝ in atTop, ∀ {ξ : UnitTorusMollifier}, (∃ t : ℝ, ∃ ht : t ∈ Set.Icc (0:ℝ) 1, ξ = segment φ ψ t ht) →
      ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained)
      (h : v.p.Origin W ξ L B), n = v.p.i.length → ∀ {K : ℝ}, 2 ≤ K → ∀ l : ℕ,
      ∀ j, ∀ hj : j < r.k, r.profile j (r.logRadius (j+1)) ≤ 1 →
      Mass.Change (law P : Measure (Space Ω)) (r.X j (r.logRadius (j+1)))
        (r.inserted h hj) (Mass.rate K l n/n/n) := by
  obtain ⟨κ,hk⟩ := slope (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
  let F := max (8*m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B) (24/(κ/6/16))
  have hk' := hk.1
  have hF : 24 ≤ κ/6/16*F :=
    (div_le_iff₀' (by positivity : 0 < κ/6/16)).mp (le_max_right _ _)
  have ht := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta)))
  filter_upwards [jump_rate q.setup hk.1 hF,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    ht.eventually (eventually_ge_atTop (2*Real.pi))]
    with n he hn hl hπ
  intro ξ hξ scope v r h h₀ K hK l j hj hq
  obtain ⟨t₀,ht₀,rfl⟩ := hξ
  subst n
  let i := v.p.i
  have hi := i.length_pos
  have h₁ : 2*Real.pi*crossRadius v.p.r j ≤ 1 := by
    have hu : crossRadius v.p.r j ≤ Real.exp (-(β/2*i.length)) := by
      refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
      rw [crossRadius,Real.sq_sqrt (v.p.r.pos _).le,sq (Real.exp _),← Real.exp_add]
      exact (v.p.r.last (j+1) (le_trans (hj.trans_le r.prior) v.inside.le)).trans
        (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h.high q.setup.beta.le] : -2*β*v.p.N ≤ -(β/2*i.length)+ -(β/2*i.length)))
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    exact hπ
  have h₂ : 8*m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B*⌊i.length⌋₊ ≤ F*i.length :=
    mul_le_mul (le_max_left _ _) (Nat.floor_le hi.le) (by positivity)
      (le_trans (mul_nonneg (by norm_num) (m.separation_pos (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B).le) (le_max_left _ _))
  obtain ⟨d,h₃⟩ := r.jump_charge h hk hj h₁ h₂
  have hτ : Real.exp (-6*i.length) ≤ v.p.τ := by
    obtain ⟨_,hb⟩ := h.born
    rw [hb.time]
    exact (Real.exp_le_exp.mpr (by linarith only [h.start.low] :
      -6*i.length ≤ -6*v.p.N)).trans
      (micro_bottom h.start.hl h.start.hb h.start.bottom h.start.high)
  refine ⟨d,1/i.length^3,by positivity,?_⟩
  exact jump_pay hn hl hK l
    ((mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ i.length^8)).trans (he hτ))
    (integral_nonneg (fun _ => sq_nonneg _)) hq

end Critical.Shield.Alarm.Visit.Retained
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmMeanWindowN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c H J : ℝ} {p : Course (Space Ω) m} {j : ℕ}


namespace Visit.Retained

theorem vary_mean_window
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ {ξ : UnitTorusMollifier}, (∃ t : ℝ, ∃ ht : t ∈ Set.Icc (0:ℝ) 1, ξ = segment φ ψ t ht) →
      ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained), v.p.Origin W ξ L B → n = v.p.i.length → ∀ j, j < r.k →
      |r.level (j+1) (r.logRadius (j+1))-r.level j (r.logRadius (j+1))| ≤ 1/n^3 := by
  obtain ⟨κ,hk⟩ := slope (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
  have ht := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta)))
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℕ) (β/2)
    (half_pos q.setup.beta)).const_mul (jumpSize q.setup κ*(2*4+1)^4)
  simp only [mul_zero,Real.rpow_natCast] at he
  filter_upwards [ht.eventually (eventually_ge_atTop (2*Real.pi)),
    he.eventually (ge_mem_nhds zero_lt_one)] with n hπ he'
  intro ξ hξ scope v r h h₀ j hj
  obtain ⟨t₀,ht₀,rfl⟩ := hξ
  subst n
  let i := v.p.i
  have hi := i.length_pos
  have h₁ : 2*Real.pi*crossRadius v.p.r j ≤ 1 := by
    have hu : crossRadius v.p.r j ≤ Real.exp (-(β/2*i.length)) := by
      refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
      rw [crossRadius,Real.sq_sqrt (v.p.r.pos _).le,sq (Real.exp _),← Real.exp_add]
      exact (v.p.r.last (j+1) (le_trans (hj.trans_le r.prior) v.inside.le)).trans
        (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h.high q.setup.beta.le] : -2*β*v.p.N ≤ -(β/2*i.length)+ -(β/2*i.length)))
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    exact hπ
  refine (r.mean_cost h hk hj h₁).trans ((le_div_iff₀ (pow_pos hi 3)).mpr ?_)
  rw [mul_assoc,mul_comm (Real.exp _)]
  exact he'

end Visit.Retained
end Critical.Shield.Alarm
end
