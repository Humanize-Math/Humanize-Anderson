import Critical.AlarmMassBaseCost
import Critical.LocalMaskScale

/-! The initial charge is uniform in the course, the retained index
and the principal matrix. All choices of constants are made before
introducing the cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c A K : ℝ}

theorem Course.Born.time {p : Course (Space Ω) m} (h : p.Born W φ L B c) :
    p.τ = micro L B p.i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  rfl

theorem Course.Born.padding {p : Course (Space Ω) m} (h : p.Born W φ L B c)
    (hj : 0 < p.r.k) {H : ℝ} (hh : 8*m.separation φ L B ≤ H) :
    8*m.padding φ p.i p.r 0 ≤ H*Real.sqrt p.τ := by
  obtain ⟨N,i,_,_,_,_,r,_,st,_,_,_,rfl⟩ := h
  have hp := m.separation_bound φ i r st.hl st.hb (le_refl 1) 0 hj
  have hw : Real.sqrt (r.t (0+1)) ≤ 2*Real.sqrt (micro L B i) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (micro_pos st.hl st.hb i).le]
    refine le_trans (b := 2^2*r.t 0) ?_ (by rw [r.start])
    refine (r.drift _ hj).2.trans (mul_le_mul_of_nonneg_right ?_ (r.pos _).le)
    linarith only [q.setup.small]
  have hc := m.cellRadius_pos r zero_lt_one 0
  have h₁ := mul_le_mul_of_nonneg_left hw (m.separation_pos φ L B).le
  have h₂ := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (micro L B i))
  change 8*m.padding φ i r 0 ≤ H*Real.sqrt (micro L B i)
  linarith only [hc,hp,h₁,h₂]

theorem Visit.Retained.initial_window
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B A : ℝ) :
    ∃ K₀ : ℝ, ∀ᶠ n : ℝ in atTop, ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained)
      (h : v.p.Origin W φ L B) {c : ℝ}, v.p.Born W φ L B c → n = v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt n ≤ A →
      ∀ {K : ℝ}, K₀ ≤ K → ∀ {l : ℕ}, 4 ≤ l → r.First h (Mass.rate K l n/n) := by
  have hd : 0 < 10*q.setup.δ := by have := q.setup.pos; positivity
  obtain ⟨κ,hk⟩ := slope hd
  obtain ⟨D,hD,hφ⟩ := φ.exists_initialNoiseTest_scale
  have ht : Tendsto (logWindow κ) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (div_pos (by norm_num) hk.1)
  refine ⟨initialConstant B (10*q.setup.δ) κ A D,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*Real.pi),
    eventually_ge_atTop (2*(φ.radius+3)),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (1:ℝ)),ht.eventually (eventually_ge_atTop (8:ℝ)),
    ht.eventually (eventually_ge_atTop (8*m.separation φ L B))]
    with n hn hπ hε hlog hH hM
  intro scope v r h c hb he hi hc K hK l hl
  subst n
  let i := v.p.i
  have ha : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hu : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    linarith only [ha,hε]
  have hπ' : 2*Real.pi*Real.sqrt v.p.τ ≤ 1 := by
    have hu : 2*Real.pi*i.ε ≤ 1 := (le_div_iff₀ i.positive).mp (by linarith only [ha,hπ])
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hu
    rw [hb.time]
    exact Real.sqrt_le_iff.mpr ⟨i.positive.le,micro_sq_le h.start.hl h.start.hb i⟩
  obtain ⟨b,hb'⟩ := r.initial_charge h hb hk hπ' (hφ i.ε i.positive hu)
    hH (hb.padding (lt_of_le_of_lt (Nat.zero_le _) v.inside) hM)
  rw [hb.time] at hb'
  refine ⟨b,1/Real.sqrt i.length,one_div_pos.mpr (Real.sqrt_pos.mpr i.length_pos),?_⟩
  have hp : 0 ≤ firstPrice (v := v) B := by unfold firstPrice price; positivity
  have he' := (mul_le_mul_of_nonneg_left hb' (sq_nonneg i.length)).trans
    (base_bound hd hk.1 h.start.hl h.start.hb hD hi hlog hc)
  exact base_charge hn hlog i.coupling_pos.le hi (clip_bound hn hi h.start.high B) he'
    hp (integral_nonneg (fun _ => sq_nonneg _)) hK hl

end Critical.Shield.Alarm
