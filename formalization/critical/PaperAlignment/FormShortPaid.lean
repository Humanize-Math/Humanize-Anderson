import Critical.JointScanPaid
import PaperAlignment.FormShortSuffix

/-! Exponential control of the difference from the microscopic reading. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance thinSelection71Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T f z₁ c M : ℝ}

def gain_σ {b : Visit (law P : Measure (Space Ω)) scope}
    (a : Base b) (j : ℕ) (d : Probe_σ b.radius T) (z : Space Ω) :=
  centeredKernelStatistic (supply P) (fun u => d.eval (b.effAt j u)) z -
    reading_σ (full b) d a.p a.a z

theorem paid_σ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (M : ℝ) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : ℕ → Visit (law P : Measure (Space Ω)) s}, (∀ n, (v n).p.Origin W φ L B) →
      Tendsto (length v) atTop atTop → ∀ (a : ∀ n, Base (v n)) (j : ℕ) (Y : ℕ → Space Ω → ℝ),
      (∀ᶠ n in atTop, (a n).p ≤ (v n).j-j ∧
        SmallSegment_σ (full (v n)) (a n).p ((v n).j-j) (a n).a (top (v n) j) f z₁ c K ∧
        ∃ d : Probe_σ (v n).radius T, top (v n) j ≤ d.stop ∧
          ∀ t : ℝ, (supply P).real {z | t < |Y n z|} =
            (supply P).real {z | t < |gain_σ (a n) j d z|}) →
      Paid v M Y (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4) := by
  let J := |rate M| + 1
  obtain ⟨K,D,N₀,hK,hD,hp⟩ := tested_path_σ W φ m h hl hb hz₁ hu ha hf htest
    (show (1:ℝ) ≤ 20 by norm_num) (show 0 ≤ J by unfold J; positivity)
  refine ⟨K,D,hK,hD,?_⟩
  intro s v ho hlen a j Y hy
  refine ⟨fun n => error D (length v n),(error_limit D).comp hlen,J,
    by unfold J; linarith only [le_abs_self (rate M)],?_⟩
  filter_upwards [hy,hlen.eventually (eventually_ge_atTop N₀)] with n hn hN
  obtain ⟨hstart,hsmall,d,hstop,he⟩ := hn
  have hr : (v n).relative j ≤ 1 := by
    rw [← top_scale]
    exact (div_le_one (v n).radius_pos).mpr (top_le _)
  have hc := hp (ho n) hN (full (v n)) d ((a n).segment j hstart) hstop hsmall (top_scale j).le hr
  have heq : reading_σ (full (v n)) d ((v n).j-j) (top (v n) j) =
      centeredKernelStatistic (supply P) (fun u => d.eval ((v n).effAt j u)) := by
    rw [reading_σ,top_field (ho n).regular]
  rw [heq] at hc
  have ha := (he (D*envelope (length v n) ((v n).relative j) 8)).le.trans hc
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_mul]
  have hid (s r : ℝ) : D*envelope s r 8 = D*r^2*(1+|Real.log r|)^4+error D s := by
    unfold envelope error
    ring
  rw [hid] at ha
  simp only [Real.norm_eq_abs]
  exact ha

end Critical.Shield.Alarm.OffBall.Source.Scan
