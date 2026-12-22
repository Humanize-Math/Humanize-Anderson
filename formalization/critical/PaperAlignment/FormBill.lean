import PaperAlignment.FormWindow

/-! Probability estimates on all fixed mesh windows. The number of
thresholds and the enlargement depend only on the relative window,
so each fixed experiment has the required strict exponential price. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Rows
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
open Classical Scan Mass Mass.Force

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {L B σ : ℝ}
variable {v : ℕ → Visit (supply P) scope} {G c H b D A : ℝ} {hσ : 0 < σ}

def Prices (v : ℕ → Visit (supply P) scope) (hσ : 0 < σ) (c : ℝ) :=
  ∀ k : ℕ, ∀ᶠ n in atTop, ∀ (d : ℕ) (o : UnitTorus),
    (supply P).real {ω | level k < score (mul_pos hσ (sq_pos_of_pos (width_pos (v n) d)))
      (width (v n) d) ((v n).effAt d) o ω} ≤
      Real.exp (-(c*level k^2)*length v n)

def crowded (v : Visit (supply P) scope) (hσ : 0 < σ) (T : ℝ) (d u k : ℕ) :=
  {ω : Space Ω | T < ((cells v d u).filter
    (fun i => 3*level k < peak v d hσ i ω)).card}

def debit (D A G c : ℝ) (k : ℕ) :=
  (quota G c k:ℝ)*(2*(price D A k+1)+1)^4

def limitPrice (D A G c : ℝ) :=
  ((G+2)/c+1)*(2*(4*D+A+1)+1)^4

theorem payment (hc : 0 < c) (G : ℝ) (u k : ℕ) : ∀ᶠ N in atTop,
    (3^4*(Real.exp (u:ℝ))^4)^quota G c k * Real.exp (-(c*level k^2*(quota G c k))*N) ≤
      Real.exp (-(G+1)*N) := by
  filter_upwards [eventually_ge_atTop ((3^4*(Real.exp (u:ℝ))^4)^quota G c k),
    eventually_ge_atTop (0:ℝ)] with N h h₀
  refine (mul_le_mul_of_nonneg_right (h.trans (show N ≤ Real.exp N by linarith only [Real.add_one_le_exp N])) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (quota_ge hc G k) h₀]

theorem crowded_price (h : m.Profiles) (hl : Tendsto (length v) atTop atTop)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hσ' : σ ≤ 1/16)
    (hc : 0 < c) (hs : Prices v hσ c) (_hg : 0 ≤ G) :
    ∃ C D A : ℝ, 0 ≤ C ∧ 1024 ≤ D ∧ 0 ≤ A ∧
      (∀ᶠ n in atTop, ∀ d i ω, peak (v n) d hσ i ω ≤ C) ∧
      ∀ d u k : ℕ, ∀ᶠ n in atTop, (supply P)
        (crowded (v n) hσ (debit D A G c k) d u k) ≤ ENNReal.ofReal
          (Real.exp (-(G+1)*length v n)) := by
  obtain ⟨H,b,N,hH,hb,hf⟩ := snapshots W φ m h L B hσ hσ'
  obtain ⟨D,hd,he⟩ := reach hH hb
  let A := 4*m.separation φ L B
  have ha : 0 ≤ A := mul_nonneg (by norm_num) (m.separation_pos φ L B).le
  refine ⟨H*loss b,D,A,mul_nonneg hH (loss_nonneg _),hd,ha,?_,?_⟩
  · filter_upwards [hl.eventually_ge_atTop N] with n hn d i ω
    exact uniform (width_pos (v n) d) hH hb (hf _ (ho n) hn d)
      (field_real_at _ _ (ho n)) _ _
  intro d u k
  filter_upwards [hl.eventually_ge_atTop N,hs k,hl.eventually (payment hc G u k)]
    with n hn ht hpay
  have h₀ : 0 ≤ D := by linarith
  have hu : 1024 ≤ D*(1+k) :=
    hd.trans (le_mul_of_one_le_right h₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hp := price_pos hd ha k
  have hu' : 2*(2*(D*(1+k)*width (v n) d)+
      m.padding φ (v n).p.i (v n).p.r ((v n).j-d)) ≤ price D A k*width (v n) d := by
    unfold price A
    linarith only [rating (v n) d (ho n)]
  have hh := localized (w := width (v n) d) (c := c*level k^2) (N := length v n)
    (width_pos (v n) d) (width_le (v n) d) hH hb hu (hf _ (ho n) hn d)
    (field_real_at _ _ (ho n)) ((Nat.sub_le _ _).trans_lt (v n).inside) hp hu' (he k)
    (ht d) (grid (v n) d) (cells (v n) d u) (quota G c k)
  rw [← ofReal_measureReal (μ := supply P) (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (hh.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (cells_count _ _ _) _) (Real.exp_pos _).le).trans hpay))

end Critical.Shield.Alarm.OffBall.Source.Rows