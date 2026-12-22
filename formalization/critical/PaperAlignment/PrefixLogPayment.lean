import PaperAlignment.PrefixLogPath

/-! Initial cancellation in the third cumulant, and costs propagated
through the complete history up to an observation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance logStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


open OffBall.Source.Boot Force.Mean Force.Mean.PairPath
local notation "μ₀" => (law P : Measure (Space Ω))

theorem log_triple_start (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hm : m.Profiles) (hb : 0 < B) :
    ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, AdmissibleRecord W φ q m L B J b.p →
      b.p.i.length = N →
        fullCost μ₀ ((full b).field 0 (start b)) (start b) tripleOrder ≤ LogBound.budget N 1024 := by
  obtain ⟨D,κ,hD,hκ,hd⟩ := triple_spread W φ m (L+1) B hm
  obtain ⟨H,hH,hh⟩ := triple_height W φ m L J hb
  filter_upwards [hd,hh,LogBound.weighted_bare hD hH hκ
    (by decide : 0 < 3) (by decide) (by decide : 1024 ≤ 2048)] with N h₁ h₂ h₃
  intro s b ha he
  subst N
  exact h₃ (h₁ ha.origin rfl (full b) 0 (Nat.zero_le _) _ (start_region b))
    (h₂ (full b) ha rfl) tripleOrder

end Critical.Shield.Method

namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
set_option maxHeartbeats 680000

variable {N U H R C B T L D p : ℝ} {j : ℕ}


open LogBound

theorem log_steps (hn : 1 ≤ N) (hl : 0 ≤ L) (hj : (j:ℝ) ≤ L*N) :
    (j:ℝ)*tiny N^1800 ≤ L*tiny N^1024 := by
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  refine (mul_le_mul hj (pow_le_pow_of_le_one ht.le (tiny_small hn)
    (show 512+1024 ≤ 1800 by decide)) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add,tiny_512 hp,← mul_assoc,mul_assoc L N,mul_inv_cancel₀ hp.ne',mul_one]

theorem log_steps' (hn : 1 ≤ N) (hl : 0 ≤ L) (hj : (j:ℝ) ≤ L*N) :
    (j:ℝ)*tiny N^1800 ≤ L*LogBound.budget N 1024 :=
  (log_steps hn hl hj).trans (mul_le_mul_of_nonneg_left (LogBound.bare hn _) hl)

theorem log_three (hn : 1 ≤ N) (hl : 0 ≤ L) (hj : (j:ℝ) ≤ L*N)
    (hc : 0 ≤ C) (hp : 0 ≤ p) (hu : p ≤ 1) (hi : H ≤ LogBound.budget N 1024) :
    C * (p*H+j*tiny N^1800+LogBound.budget N 1024) ≤ C*(L+2)*LogBound.budget N 1024 := by
  have ht := budget_pos hn 1024
  have h₀ := (mul_le_mul_of_nonneg_left hi hp).trans
    (mul_le_of_le_one_left (by positivity) hu)
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ (log_steps' hn hl hj))
    (le_refl _)) hc).trans_eq (by ring)

theorem log_speed_bound (hn : 1 ≤ N) (hu : 0 ≤ U) (hc : 0 ≤ C)
    (hr : 0 ≤ R) (hb : 0 ≤ B) (ht : 0 ≤ T) :
    C*(T*LogBound.budget N 1024 + 2*((U+R/N)*(B/N))) ≤
      C*(T+2*R*B+2*B)*(LogBound.budget N 1024 + U/N) := by
  have h := zero_lt_one.trans_le hn
  have h₀ := budget_pos hn 1024
  have h₁ : N⁻¹*N⁻¹ ≤ LogBound.budget N 1024 := by
    rw [← tiny_512 h,← pow_add]
    exact LogBound.bare hn _
  have hs : C*(T*LogBound.budget N 1024 + 2*((U+R/N)*(B/N))) =
      C*((T*LogBound.budget N 1024 + (2*R*B)*(N⁻¹*N⁻¹)) + (2*B)*(U/N)) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hs,mul_assoc C, mul_add (T + 2 * R * B + 2 * B)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc
  · rw [add_mul,add_mul T]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem log_cap (hc : 0 ≤ C) (hb : 0 ≤ B) (ht : 0 ≤ T) (hl : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {N p U H : ℝ} {j : ℕ},
      1 ≤ N → 0 ≤ p → 0 ≤ U → H ≤ B/N → (j:ℝ) ≤ L*N →
      C * (p*H+j*tiny N^1800+T*(LogBound.budget N 1024+U/N)) ≤ D/N*p + D*LogBound.budget N 1024 + D/N*U := by
  let D := C*B + C*(L+T) + C*T
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro N p U H j hn hp hu hh hj
  have h := zero_lt_one.trans_le hn
  have ht' := budget_pos hn 1024
  have h₀ : C*B ≤ D := (le_add_of_nonneg_right (show 0 ≤ C*(L+T) by positivity)).trans
    (le_add_of_nonneg_right (by positivity))
  have h₁ : C*(L+T) ≤ D := (le_add_of_nonneg_left (show 0 ≤ C*B by positivity)).trans
    (le_add_of_nonneg_right (by positivity))
  have h₂ : C*T ≤ D := le_add_of_nonneg_left (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh hp)
    (log_steps' hn hl hj)) (le_refl _)) hc).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h₀ h.le) hp)
      (mul_le_mul_of_nonneg_right h₁ ht'.le))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ h.le) hu))
  ring


end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
