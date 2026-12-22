import Critical.SpatialPackets
import Critical.ContactQuarterLocal

/-! Failure of the weighted kernel estimate forces one genuinely
large quarter-kernel entry in a fixed neighbourhood. Both endpoints
are localized, which also bounds the cost of truncating the inputs. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}


abbrev Edge := UnitTorus × UnitTorus

def Peak (Y : Edge → ℂ) (x : UnitTorus) (s D d : ℝ) :=
  ∃ e : Edge, dist e.1 x < D*s ∧ dist e.2 x < D*s ∧ d < s^4*‖Y e‖

theorem small_tail (h : 0 < c) (hd : 0 < d) (C : ℝ) :
    ∃ R : ℝ, 0 < R ∧ C * Real.exp (-(c*R)) ≤ d := by
  have hh := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop h))).const_mul C
  rw [mul_zero] at hh
  obtain ⟨R,hR,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (hh.eventually (gt_mem_nhds hd))).exists
  exact ⟨R,hR,he.le⟩

theorem peak_constants (hC : 0 < C) (hc : 0 < c) (hb : 0 < b) (hγ : 0 < γ)
    (hγ' : γ ≤ c/2) (hd : 0 < d) (hK : 0 < K) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ {s : ℝ}, 0 < s → ∀ {Y : Edge → ℂ},
      (∀ p q, s^4*‖Y (p,q)‖ ≤ C*Real.exp (-(c*(dist p q/s)))) →
      ∀ x u : UnitTorus, dist u x ≤ (K+1)*s →
      ∀ p q : UnitTorus,
      d/s^4*Real.exp (b*(dist u p/s)-γ*(dist p q/s)) < ‖Y (p,q)‖ →
      Peak Y x s D δ := by
  obtain ⟨P,hP,h₁⟩ := small_tail hb hd C
  obtain ⟨Q,hQ,h₂⟩ := small_tail (half_pos hc) hd C
  refine ⟨P+Q+(K+1),d*Real.exp (-(γ*Q)),by positivity,by positivity,?_⟩
  intro s hs Y hY x u hu p q he
  rw [div_mul_eq_mul_div,div_lt_iff₀' (by positivity)] at he
  have ha := he.trans_le (hY p q)
  rw [← lt_div_iff₀ (Real.exp_pos _),mul_div_assoc,← Real.exp_sub] at ha
  have h₀ := mul_nonneg hb.le (div_nonneg (dist_nonneg : 0 ≤ dist u p) hs.le)
  have h₃ := mul_le_mul_of_nonneg_right hγ'
    (div_nonneg (dist_nonneg : 0 ≤ dist p q) hs.le)
  have h₄ := mul_nonneg hc.le (div_nonneg (dist_nonneg : 0 ≤ dist p q) hs.le)
  have hp : dist u p/s < P := by
    by_contra! h
    exact (not_lt_of_ge h₁) (ha.trans_le (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h hb.le])) hC.le))
  have hq : dist p q/s < Q := by
    by_contra! h
    exact (not_lt_of_ge h₂) (ha.trans_le (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [h₀,h₃,mul_le_mul_of_nonneg_left h hc.le])) hC.le))
  have hp' : dist p x < P*s+(K+1)*s := by
    rw [dist_comm u p] at hp
    exact (dist_triangle p u x).trans_lt (add_lt_add_of_lt_of_le ((div_lt_iff₀ hs).mp hp) hu)
  refine ⟨(p,q),?_,?_,?_⟩
  · change dist p x < _
    linarith only [hp',mul_pos hQ hs]
  · change dist q x < _
    have ht := dist_triangle q p x
    rw [dist_comm q p] at ht
    linarith only [hp',ht,(div_lt_iff₀ hs).mp hq]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [h₀,mul_le_mul_of_nonneg_left hq.le hγ.le]))
      hd.le) he

end Critical.Shield.Spatial
