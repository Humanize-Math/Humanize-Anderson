import Critical.AlarmMassLimit
import Critical.AlarmMassEnvelope

/-! Prefix variance from pointwise clock and insertion estimates.
An error of order (log L)^P L^(-3/2) is allowed in the initial
variance and both endpoint regions. The bulk and each jump are
charged at one further inverse power of L. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology

set_option maxHeartbeats 850000

namespace Mass

def rate (K : ℝ) (P : ℕ) (L : ℝ) :=
  K*((Real.log L)^P / L^(1/2:ℝ))

theorem rate_zero (K : ℝ) (P : ℕ) : Tendsto (rate K P) atTop (𝓝 0) := by
  simpa only [rate,Real.rpow_natCast,mul_zero] using
    ((isLittleO_log_rpow_rpow_atTop (P:ℝ) (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.const_mul K)

end Mass

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem Visit.Retained.Dynamics.cost {r : v.Retained} {A H : ℝ}
    (d : r.Dynamics A) (h : v.p.Origin W φ L B) (hc : d.run.Costs H v.p.i.length) :
    d.run.total ≤ (5+q.setup.loss.K)*H := by
  have hh := h.regular
  have hl := v.p.i.length_pos
  apply hc.bound hl
  · have hm := (hh.margin v.j v.inside).1
    have hu : |v.p.x| ≤ 2*β/1000 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hz,he⟩ := h
      rw [he]
      exact hz
    change r.logRadius (r.k+1)-r.logRadius 0 ≤ 2*v.p.i.length
    rw [← div_le_iff₀ hl,r.shift]
    have hn := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 20)
      (Real.log_nonneg hh.large.le)) hl.le
    change β/3 ≤ 1+v.p.x-elapsed v.p.i v.p.τ v.time at hm
    linarith only [hm,hn,(abs_le.mp hu).2,q.beta]
  · have hk : r.k + 1 ≤ v.p.r.k := r.prior.trans_lt v.inside
    exact (Nat.cast_le.mpr hk).trans (v.p.r.count.trans
      (mul_le_mul_of_nonneg_left h.start.low q.setup.loss.pos.le))

theorem MassData.of_costs (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1))
    (K : ℝ) (p : ℕ)
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      ∃ d : (step n).Dynamics (coefficient (G n)), d.run.Costs
        (Mass.rate K p (length b n)/length b n) (length b n)) :
    MassData step := by
  have he := ((Mass.rate_zero K p).comp hl).const_mul (5+q.setup.loss.K)
  rw [mul_zero] at he
  refine ⟨G,_,hG,he,?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨hx,d,hd⟩ := hn
  refine ⟨hx,d,?_⟩
  have hp : 0 < length b n := (b n).p.i.length_pos
  refine (mul_le_mul_of_nonneg_left (d.cost (h n) hd) hp.le).trans_eq ?_
  change length b n * ((5+q.setup.loss.K)*(Mass.rate K p (length b n)/length b n)) =
    (5+q.setup.loss.K)*Mass.rate K p (length b n)
  rw [mul_left_comm,mul_div_cancel₀ _ hp.ne']

end Critical.Shield.Alarm
