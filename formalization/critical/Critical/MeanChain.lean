import Critical.MeanSeedTrack

/-! Sum the first-order evolution along the prefix, keeping the
terminal smoothing fixed, including a partial final interval. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance meanChainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 280000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean



variable (r : Track v)

theorem mean_start_le (hj : j ≤ r.k) : r.logRadius 0 ≤ r.logRadius j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans (r.ordered _ (Nat.le_of_succ_le hj))

def MajorizesMean (r : Track v) (y : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
    t < y → due μ₀ (r.field j t) t y ≤ F t

theorem mean_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : Track v) {j : ℕ} {x y E : ℝ}, v.p.Origin W φ L B → MovingProbes m →
      Real.exp y ≤ 1 → 2*Real.pi*Real.exp y ≤ 1 → r.MeanJumps y E →
      ∀ F : ℝ → ℝ, ContinuousOn F (Icc (r.logRadius 0) y) → r.MajorizesMean y F →
      j ≤ r.k → x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) → x ≤ y →
      Mean.price (supply P) (r.field j x) y ≤
        Mean.price (supply P) (r.field 0 (r.logRadius 0)) y + (j:ℝ)*E +
          C*∫ t in Ioc (r.logRadius 0) x, F t := by
  obtain ⟨C,hC,h⟩ := mean_interval
  refine ⟨C,hC,?_⟩
  intro β Ω _ P W φ q m L B scope v r j x y E ho hm hr hπ he F hc hd hj hx hxy
  have int {a b : ℝ} (ha : r.logRadius 0 ≤ a) (hb : b ≤ y) (hab : a ≤ b) :
      IntervalIntegrable F volume a b :=
    (hc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have step (i : ℕ) (hi : i ≤ r.k) {u : ℝ}
      (hu : u ∈ Icc (r.logRadius i) (r.logRadius (i+1))) (huy : u ≤ y) :=
    h r ho hm hi hu huy hr hπ F (int (r.mean_start_le hi) huy hu.1).1
      (fun t ht => hd i hi t ⟨ht.1,ht.2.trans_le hu.2⟩ (ht.2.trans_le huy))
  induction j generalizing x with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul,add_zero] using step 0 hj hx hxy
  | succ j ih =>
    have h₀ := r.mean_start_le hj
    have hu := hx.1.trans hxy
    have hv := ih (Nat.le_of_succ_le hj) (r.incoming hj) hu
    have ht : Mean.price (supply P) (r.field (j+1) (r.logRadius (j+1))) y ≤
        Mean.price (supply P) (r.field j (r.logRadius (j+1))) y + E := he j hj
    have hs := step (j+1) hj hx hxy
    have heq := intervalIntegral.integral_add_adjacent_intervals
      (int le_rfl hu h₀) (int h₀ hxy hx.1)
    rw [intervalIntegral.integral_of_le h₀,intervalIntegral.integral_of_le hx.1,
      intervalIntegral.integral_of_le (h₀.trans hx.1)] at heq
    rw [Nat.cast_succ,← heq]
    exact hs.trans ((add_le_add (ht.trans (add_le_add hv le_rfl)) le_rfl).trans_eq (by ring))

theorem mean_count (K : ℝ) :
    ∀ᶠ l in atTop, ∀ {j : ℕ}, (j:ℝ) ≤ K*l → tiny l^506 + j*tiny l^1800 ≤ tiny l^505 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tiny_margins (1+|K|)] with l hl hc
  intro j hj
  have hp := zero_lt_one.trans_le hl
  have ht := tiny_pos hp
  have hu : (j:ℝ)*tiny l^1800 ≤ |K| * tiny l^506 := by
    refine (mul_le_mul (hj.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hp.le))
      (pow_le_pow_of_le_one ht.le (tiny_small hl) (show 512+506 ≤ 1800 by decide))
      (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add,tiny_512 hp,← mul_assoc, mul_assoc |K| l, mul_inv_cancel₀ hp.ne',mul_one]
  refine (add_le_add le_rfl hu).trans ?_
  rw [← one_add_mul,show 506 = 505 + 1 from rfl,pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (hc.trans (by norm_num))

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
