import PaperAlignment.PrefixThermalTrack
import Critical.MeanChain

/-! Summing the mean estimate across arcs in one heat convention. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance widthMeanSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1050000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

def MajorizesMean_σ (r : Track v) (y : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
    t < y → due_σ μ₀ (r.field j t) t y ≤ F t

theorem mean_sum_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : Track v) {j : ℕ} {x y E : ℝ}, v.p.Origin W φ L B → MovingProbes m →
      Real.exp y ≤ 1 → 2*Real.pi*Real.exp y ≤ 1 → r.MeanJumps_σ y E →
      ∀ F : ℝ → ℝ, ContinuousOn F (Icc (r.logRadius 0) y) → r.MajorizesMean_σ y F →
      j ≤ r.k → x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) → x ≤ y →
      Mean.price_σ (supply P) (r.field j x) y ≤
        Mean.price_σ (supply P) (r.field 0 (r.logRadius 0)) y + (j:ℝ)*E +
          C*∫ t in Ioc (r.logRadius 0) x, F t := by
  obtain ⟨C,hC,h⟩ := mean_interval_σ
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
    have ht : Mean.price_σ (supply P) (r.field (j+1) (r.logRadius (j+1))) y ≤
        Mean.price_σ (supply P) (r.field j (r.logRadius (j+1))) y + E := he j hj
    have hs := step (j+1) hj hx hxy
    have heq := intervalIntegral.integral_add_adjacent_intervals
      (int le_rfl hu h₀) (int h₀ hxy hx.1)
    rw [intervalIntegral.integral_of_le h₀,intervalIntegral.integral_of_le hx.1,
      intervalIntegral.integral_of_le (h₀.trans hx.1)] at heq
    rw [Nat.cast_succ,← heq]
    exact hs.trans ((add_le_add (ht.trans (add_le_add hv le_rfl)) le_rfl).trans_eq (by ring))


end Critical.Shield.Alarm.OffBall.Source.Scan.Track
