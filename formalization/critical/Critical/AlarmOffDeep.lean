import Critical.JointOffVisit
import Critical.AlarmRawSelected

/-! A genuinely shrinking conditioning ball cannot occur on a
bounded sequence of insertion indices. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped ENNReal FixedMass Topology InnerProductSpace
local instance alarmOffDeepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 114000

variable {β L B H M J : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {A : ℕ → Set (Space Ω)} {κ : ℕ → ℝ}


theorem mollifier_positive (φ : UnitTorusMollifier) : 0 < φ.radius := by
  by_contra! h
  have he : ∀ᵐ z ∂(volume : Measure (Coordinates 4)), z ≠ 0 := by
    rw [ae_iff]
    simp
  have he' : (∫ z, φ.φ z) = ∫ _ : Coordinates 4, (0:ℝ) :=
    integral_congr_ae (he.mono fun z hz => φ.support _ (h.trans_lt (norm_pos_iff.mpr hz)))
  rw [φ.mass,integral_zero] at he'
  exact one_ne_zero he'

theorem shrink_deep (ho : ∀ n, (v n).p.Origin W φ L B)
    (hk : Tendsto κ atTop (𝓝 0)) (h : ∀ n, Shrink W φ (v n) (A n) (κ n)) :
    Tendsto (fun n => (v n).j) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  let G := Real.sqrt ((1+q.setup.g)^(K+1))
  have hg : 0 < G := Real.sqrt_pos.mpr (pow_pos (add_pos zero_lt_one q.setup.ratio) _)
  filter_upwards [hk.eventually (gt_mem_nhds (div_pos (mollifier_positive φ) hg))]
    with n hn
  by_contra! hK
  let i := (v n).p.i
  have hm : micro L B i ≤ i.ε^2 := by
    have hu := Nat.lt_floor_add_one i.length
    have hl := (ho n).start.hl
    have hb := (ho n).start.hb
    have he : Real.exp (-2*i.length) = i.ε^2 := by
      rw [neg_mul,Real.exp_neg,← Seed.inv_sq,one_div,inv_inv]
    unfold micro
    exact (div_le_self (Real.exp_pos _).le (by linarith)).trans
      ((Real.exp_le_exp.mpr (by linarith)).trans_eq he)
  have ht := (Direct.few_steps (ho n) hK.le).trans (mul_le_mul_of_nonneg_left hm
    (pow_nonneg (add_pos zero_lt_one q.setup.ratio).le _))
  have hr : (v n).radius ≤ G*i.ε := by
    unfold G
    rw [← Real.sqrt_sq i.positive.le,← Real.sqrt_mul (pow_nonneg
      (add_pos zero_lt_one q.setup.ratio).le _)]
    exact Real.sqrt_le_sqrt ht
  obtain ⟨l,_,_,R,hR,he,_⟩ := h n
  have hd : i.ε*φ.radius ≤ κ n*(v n).radius :=
    (le_max_left _ _).trans ((le_add_of_nonneg_left hR.le).trans he)
  have hp := mul_pos i.positive (mollifier_positive φ)
  have hh : 0 < κ n := pos_of_mul_pos_left (hp.trans_le hd) (v n).radius_pos.le
  exact not_lt_of_ge (hd.trans (mul_le_mul_of_nonneg_left hr hh.le))
    (by rw [← mul_assoc,mul_comm (i.ε)]; exact
      mul_lt_mul_of_pos_right ((lt_div_iff₀ hg).mp hn) i.positive)

end Critical.Shield.Alarm.OffBall

