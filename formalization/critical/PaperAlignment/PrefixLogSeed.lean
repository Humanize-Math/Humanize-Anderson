import PaperAlignment.PrefixLogBudget

/-! Initial mean, with the original second power of the coupling.
Reserve two powers of the logarithm for fixed factors and the sum of jumps. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.LogBound

def firstRate (N : ℝ) := scale N^2 * budget N 512

theorem first_rate_ge {N : ℝ} (hn : 1 ≤ N) : budget N 512 ≤ firstRate N :=
  le_mul_of_one_le_left (budget_pos hn _).le (one_le_pow₀ (scale_one hn))

theorem inv_rate {N : ℝ} (hn : 1 ≤ N) : N⁻¹ ≤ firstRate N :=
  (inv_first hn).trans (first_rate_ge hn)

theorem second_rate {N : ℝ} (hn : 1 ≤ N) : budget N 1024 ≤ N⁻¹*firstRate N := by
  have hp := zero_lt_one.trans_le hn
  rw [inv_second hp]
  exact mul_le_mul_of_nonneg_left (first_rate_ge hn) (by positivity)

end Critical.Shield.Alarm.Mass.Force.Mean.LogBound

namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance logMeanSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 720000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean



open Boot

open Force.Mean.LogBound

theorem log_mean_seed {D K A κ γ : ℝ} (hK : 0 ≤ K) (hk : 0 < κ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hmv : MovingProbes m) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      AdmissibleRecord W φ q m L B J v.p → v.p.i.length = l → ∀ y, r.logRadius 0 ≤ y →
      r.SlotPrices 1 D K A κ γ y →
      Mean.price (supply P) (r.field 0 (r.logRadius 0)) y ≤ LogBound.scale l*LogBound.budget l 512 := by
  obtain ⟨C,hC,h⟩ := initial_transport
  obtain ⟨U,hU,hu⟩ := Mean.clear
  obtain ⟨T,hT,ht⟩ := mean_seed_height W φ m L B J

  filter_upwards [above (C*U),ht,weighted_bare hK hT hk (by decide : 0 < 1)
    (by decide) (by decide : 512 ≤ 2048),eventually_ge_atTop (1:ℝ)] with l hc hp hs hn
  intro s v r ho hl y hy hw
  subst l
  have hx : r.logRadius 0 ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) :=
    ⟨le_rfl,r.ordered 0 (Nat.zero_le _)⟩
  have hv := r.mean_valid ho.origin hmv (Nat.zero_le _) hx

  have hh : Mean.rawCost (r.logRadius 0) (read
      (tensor (I:=Fin 1) (supply P) (r.field 0 (r.logRadius 0)) (r.logRadius 0))) ≤ LogBound.budget v.p.i.length 512 :=
    hs (hw.kernel 0 (Nat.zero_le _) _ hx) (hp r ho rfl) physicalMeanEndpointOrder
  have he := hu (r.logRadius 0) _ (Mean.first_cont (supply P) (r.logRadius 0) hv.measured)
  refine (h hy hv).trans ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hh hU)) hC).trans ?_)

  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (budget_pos hn _).le

theorem log_count (K : ℝ) :
    ∀ᶠ l in atTop, ∀ {j : ℕ}, (j:ℝ) ≤ K*l →
      LogBound.scale l*LogBound.budget l 512 + j*tiny l^1800 ≤ firstRate l := by
  filter_upwards [eventually_ge_atTop (1:ℝ),above (1+|K|)] with l hl hc
  intro j hj
  have hp := zero_lt_one.trans_le hl
  have ht := tiny_pos hp
  have hu : (j:ℝ)*tiny l^1800 ≤ |K| * tiny l^512 := by
    refine (mul_le_mul (hj.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hp.le))
      (pow_le_pow_of_le_one ht.le (tiny_small hl) (show 512+512 ≤ 1800 by decide))
      (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add,tiny_512 hp,← mul_assoc, mul_assoc |K| l, mul_inv_cancel₀ hp.ne',mul_one]
  refine (add_le_add le_rfl (hu.trans (mul_le_mul_of_nonneg_left (bare hl 512)
    (abs_nonneg _)))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hc (zero_le_one.trans (scale_one hl)),mul_le_mul_of_nonneg_left (scale_one hl) (abs_nonneg K)]) (budget_pos hl _).le

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
