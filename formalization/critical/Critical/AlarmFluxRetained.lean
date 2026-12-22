import Critical.AlarmFluxInterior
import Critical.AlarmFluxLedger
import Critical.AlarmFluxBrief
import Critical.AlarmMassRandom

/-! A single relative marginal on the retained prefix suffices. No
estimate is imposed on the marked marginal above the retained cut. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable (r : v.Retained) {A ε G H E : ℝ}

theorem tick_same (hj : j ≤ r.k) : r.logRadius j = (full v).logRadius j := by
  rw [Visit.Retained.logRadius,if_pos hj]
  rfl

theorem earlier_field (hj : j ≤ r.k) : r.field j = (full v).field j := by
  funext x z
  rw [Visit.Retained.field,min_eq_left hj]
  rfl

theorem variance_control (ho : v.p.Origin W φ L B)
    (d : r.Dynamics A) (ha : 2 ≤ A) (hu : A ≤ 100) (hc : A/v.p.i.strength^2 = 1+v.p.x)
    (hd : v.p.i.length*d.run.total ≤ ε) (hs : ε ≤ β/2400)
    (hj : j < r.k) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    r.profile j x ≤ 1200/β/v.p.i.length ∧
    |2*loop A*r.profile j x - 1/(4*remaining v x)| ≤ (3600/β^2)*ε/v.p.i.length := by
  have hp := v.p.i.length_pos
  have hA := lt_of_lt_of_le zero_lt_two ha
  have hq : 1 ≤ v.p.i.length * (v.p.i.strength^2/v.p.i.length) := by
    rw [mul_div_cancel₀ _ hp.ne']
    have hh := (div_le_iff₀ (sq_pos_of_pos v.p.i.coupling_pos)).mp
      (hc.trans_le (show 1+v.p.x ≤ 2 by linarith only [q.short,(abs_le.mp ho.clock).2]))
    linarith only [hh,ha]
  have hi : j < d.run.n := Nat.lt_succ_of_lt hj
  obtain ⟨hb,he⟩ := d.run.interior hi hx hA hp hq hd
    (by linarith only [q.short,hs])
  have hm := hx.2
  rw [tick_same r hj] at hm
  have ht : x ≤ Scan.top v 0 := hm.trans (Scan.log_order (full v)
    (Nat.succ_le_succ (hj.le.trans r.prior)) le_rfl)
  have heq : A/(v.p.i.strength^2/v.p.i.length)-(x-r.logRadius 0) = remaining v x := by
    rw [remaining,horizon,← hc,tick_same r (Nat.zero_le _),div_div_eq_mul_div,
      div_mul_eq_mul_div,mul_comm A]
    rfl
  change |A/(v.p.i.length*r.profile j x) -
    (A/(v.p.i.strength^2/v.p.i.length)-(x-r.logRadius 0))/v.p.i.length| ≤ _ at he
  rw [heq] at he
  exact coefficient_interior hA hu q.beta hp hb (remaining_lower ho ht) hs he

def Mixed (G : ℝ) : Prop :=
  ∀ j < r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    volumeCost (mixedError v j x (r.profile j x)) ≤ radiusTime x * r.allowance G x

def clockCharge (q : Seed.Plan β) (G H E ε : ℝ) :=
  32*G + ((1200/β)*E + 2*H + (3600/β^2)*ε)*(2/(10*q.setup.δ))^2

theorem prefix_clockCharge (ho : v.p.Origin W φ L B)
    (d : r.Dynamics A) (ha : 2 ≤ A) (hu : A ≤ 100) (hc : A/v.p.i.strength^2 = 1+v.p.x)
    (hd : v.p.i.length*d.run.total ≤ ε) (hs : ε ≤ β/2400)
    (hh : r.RandomTerms A H) (hg : Mixed r G)
    (hE : 0 ≤ E) (he : ∀ x, radiusTime x ≤ v.cut → edgeError v.p.a x A ≤ E)
    (ht : ∀ x, radiusTime x ≤ v.cut → (radiusTime x/4)^2 * scalarTrace (radiusTime x/4) ≤ 1)
    (hj : j < r.k) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    |driftError v j x| ≤ r.allowance (clockCharge q G H E ε) x := by
  obtain ⟨hb,hr⟩ := variance_control r ho d ha hu hc hd hs hj hx
  have hp := r.below_cut hj.le hx.2
  have h₁ := hh.mean j hj.le x hx hb
  rw [earlier_field r hj.le] at h₁
  have h₂ : |r.profile j x| * edgeError v.p.a x A ≤ (1200/β)*E/v.p.i.length := by
    rw [abs_of_nonneg (show 0 ≤ r.profile j x from variance_nonneg _ _)]
    refine (mul_le_mul hb (he x hp) (by unfold edgeError; positivity)
      (by have := q.beta; have := v.p.i.length_pos; positivity)).trans_eq ?_
    ring
  have hx' := hx
  rw [tick_same r hj.le,tick_same r hj] at hx'
  refine (drift_bound ho (hj.le.trans r.prior) hx' (ht x hp) (hg j hj x hx) h₁ h₂ hr).trans ?_
  have hβ := q.beta
  have hε := (mul_nonneg v.p.i.length_pos.le d.run.nonneg).trans hd
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add (r.allowance_base (H := (1200/β)*E) (by positivity) x) le_rfl)
      (r.allowance_base (H := (3600/β^2)*ε) (by positivity) x)) (sq_nonneg _))).trans_eq ?_
  unfold clockCharge Visit.Retained.allowance
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark

