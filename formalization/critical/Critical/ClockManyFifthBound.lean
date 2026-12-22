import Critical.ClockManySpeed

/-! The fifth cumulant is negligible except for its rapidly shrinking initial layer. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}

open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}

open WickPrefix


namespace Angular
open Alarm.Mass.Force.Mean PairPath

theorem layered {C n o : ℝ} (hc : 0 ≤ C) (hN : 1 ≤ N) (hn : n ≤ C*N)
    (ht : o ≤ t) :
    tiny N^1518*scaling 5 o + (tiny N^1755 + n*tiny N^2500)*scaling 5 t ≤
      ((1+C)*tiny N^1755 + tiny N^1518*Real.exp (-(t-o)))*scaling 5 t := by
  have hp := zero_lt_one.trans_le hN
  have hu := tiny_pos hp
  have h₀ : n*tiny N^2500 ≤ C*tiny N^1755 := by
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
    rw [show (2500:ℕ) = 512+1988 from rfl,pow_add,tiny_512 hp,
      ← mul_assoc,mul_assoc C N, mul_inv_cancel₀ hp.ne',mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.le (tiny_small hN) (by decide)) hc
  have h₁ : scaling 5 o ≤ Real.exp (-(t-o))*scaling 5 t := by
    change Real.exp o^6 ≤ Real.exp (-(t-o))*Real.exp t^6
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [ht]
  linarith only [mul_le_mul_of_nonneg_right h₀ (scaling_pos 5 t).le,
    mul_le_mul_of_nonneg_left h₁ (pow_nonneg hu.le 1518)]

theorem fifth (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        loadAt μ₀ (r.field j t) 5 t ≤ ((1+q.setup.loss.K)*tiny N^1755 +
          tiny N^1518*Real.exp (-(t-r.logRadius 0)))*scaling 5 t := by
  filter_upwards [fifth_speed (scope:=scope) h hb d,
    profiles (scope:=scope) h hb d (show 3 ≤ 5 by decide) (by decide),
    h.many_jump (scope:=scope) d (show 2 ≤ 5 by decide) (by decide),
    eventually_ge_atTop (1:ℝ)] with N hp h₅ he hN
  intro b hlen hv r
  subst N
  have ho := hv.1.origin
  have hk : (r.k:ℝ) ≤ q.setup.loss.K*b.p.i.length :=
    (Nat.cast_le.mpr (r.prior.trans b.inside.le)).trans
      (b.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  have hu := tiny_pos b.p.i.length_pos
  have hh : Summed μ₀ (fun j => r.field j ∘ r.restrictArc j)
      (fun j => r.velocity j ∘ r.restrictArc j) r.logRadius r.k 5
      (tiny b.p.i.length^1518) (tiny b.p.i.length^1755) (tiny b.p.i.length^2500) := by
    refine ⟨by positivity,by positivity,by decide,r.ordered,fun j hj => r.actual_segment ho hj,?_,?_,?_⟩
    · have h₁ := left_mem_Icc.mpr (r.ordered 0 (Nat.zero_le _))
      rw [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same h₁]
      have h₂ := (cost_raw fifthOrder ((r.inputs ho (Nat.zero_le _) h₁).tensor_cont μ₀)
        (station (r.stationary ho d.moving (Nat.zero_le _) h₁)) _).trans
        (h₅ b rfl hv r 0 (Nat.zero_le _) _ h₁ fifthOrder)
      rw [loadAt_cost μ₀ _ (by decide : 3 ≤ 5)] at h₂
      exact (div_le_iff₀ (scaling_pos _ _)).mp h₂
    · intro j hj t ht
      simp only [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same (Ioo_subset_Icc_self ht)]
      exact hp b rfl hv r j hj t ht
    · intro j hj
      simp only [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same (r.outgoing hj),
        fixTime_same (r.incoming hj)]
      exact he b rfl hv r j hj
  intro j hj t ht
  have hm := hh.bound j hj t ht
  rw [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same ht] at hm
  exact hm.trans (layered q.setup.loss.pos.le hN hk ((r.before hj).trans ht.1))

end Angular
end Critical.Shield.Method

