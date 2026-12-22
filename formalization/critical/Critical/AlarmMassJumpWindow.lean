import Critical.AlarmMassJumpRate
import Critical.AlarmMassBaseWindow
import Critical.AlarmMassBootstrap

/-! Uniform variance perturbation for all insertions before the
retained cutoff, whenever the incoming profile is at most one. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) (L B : ℝ)

theorem jump_window :
    ∀ᶠ n : ℝ in atTop, ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained)
      (h : v.p.Origin W φ L B), n = v.p.i.length → ∀ {K : ℝ}, 2 ≤ K → ∀ l : ℕ,
      ∀ j, ∀ hj : j < r.k, r.profile j (r.logRadius (j+1)) ≤ 1 →
      Change (law P : Measure (Space Ω)) (r.X j (r.logRadius (j+1)))
        (r.inserted h hj) (Mass.rate K l n/n/n) := by
  obtain ⟨κ,hk⟩ := slope (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
  let F := max (8*m.separation φ L B) (24/(κ/6/16))
  have hk' := hk.1
  have hF : 24 ≤ κ/6/16*F :=
    (div_le_iff₀' (by positivity : 0 < κ/6/16)).mp (le_max_right _ _)
  have ht := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta)))
  filter_upwards [jump_rate q.setup hk.1 hF,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    ht.eventually (eventually_ge_atTop (2*Real.pi))]
    with n he hn hl hπ
  intro scope v r h h₀ K hK l j hj hq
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
  have h₂ : 8*m.separation φ L B*⌊i.length⌋₊ ≤ F*i.length :=
    mul_le_mul (le_max_left _ _) (Nat.floor_le hi.le) (by positivity)
      (le_trans (mul_nonneg (by norm_num) (m.separation_pos φ L B).le) (le_max_left _ _))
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
