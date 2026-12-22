import Critical.OriginJetWave

/-! Accounting for weak powers of the logarithm in the two-mode
estimate. Every exponent here is relative to the hundredth root. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ}
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
variable {x a b : ℝ} {m n l : ℤ}

structure Scale (x : ℝ) (m : ℤ) (a : ℝ) : Prop where
  big : 2 ≤ x
  nn : 0 ≤ a
  le : a ≤ x^m

namespace Scale

theorem unit (h : Scale x m a) : 1 ≤ x := by linarith only [h.big]

theorem pos (h : Scale x m a) : 0 < x := zero_lt_one.trans_le h.unit

theorem widen (h : Scale x m a) (hm : m ≤ n) : Scale x n a :=
  ⟨h.big,h.nn,h.le.trans (zpow_le_zpow_right₀ h.unit hm)⟩

theorem shrink (h : Scale x m a) (hb : 0 ≤ b) (hl : b ≤ a) : Scale x m b :=
  ⟨h.big,hb,hl.trans h.le⟩

theorem one (hx : 2 ≤ x) : Scale x 0 1 :=
  ⟨hx,zero_le_one,(zpow_zero _).ge⟩

theorem fixed (hx : 2 ≤ x) (ha : 0 ≤ a) (hu : a ≤ x) : Scale x 1 a :=
  ⟨hx,ha,by simpa only [zpow_one] using hu⟩

theorem weak (hx : 2 ≤ x) (ha : 0 ≤ a) {k : ℕ} (h : a*x^k ≤ 1) :
    Scale x (-(k:ℤ)) a := by
  have hp : 0 < x := by linarith only [hx]
  refine ⟨hx,ha,?_⟩
  rw [zpow_neg,zpow_natCast,← one_div,le_div_iff₀ (by positivity)]
  exact h

theorem mul (ha : Scale x m a) (hb : Scale x n b) : Scale x (m+n) (a*b) := by
  refine ⟨ha.big,mul_nonneg ha.nn hb.nn,?_⟩
  rw [zpow_add₀ ha.pos.ne']
  exact mul_le_mul ha.le hb.le hb.nn (ha.nn.trans ha.le)

theorem sq (ha : Scale x m a) : Scale x (m+m) (a^2) := by
  rw [pow_two]
  exact ha.mul ha

theorem root (ha : Scale x m a) (h : m ≤ n+n) : Scale x n (Real.sqrt a) := by
  have hp := ha.pos
  exact ⟨ha.big,Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [pow_two,← zpow_add₀ hp.ne']
    exact (ha.widen h).le⟩⟩

theorem add (ha : Scale x m a) (hb : Scale x n b)
    (h : m < l) (h' : n < l) : Scale x l (a+b) := by
  have hp := ha.pos
  refine ⟨ha.big,add_nonneg ha.nn hb.nn,?_⟩
  calc
    _ ≤ x^(l-1)+x^(l-1) := add_le_add (ha.widen (by omega : m ≤ l-1)).le
      (hb.widen (by omega : n ≤ l-1)).le
    _ ≤ x^(l-1)*x := by rw [← mul_two]; gcongr; exact ha.big
    _ = _ := by rw [← zpow_add_one₀ hp.ne',sub_add_cancel]

theorem times (ha : Scale x m a) (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ x) :
    Scale x (m+1) (d*a) := by
  rw [mul_comm]
  exact ha.mul (fixed ha.big hd hu)

end Scale

theorem jet_size {s C D E J v M R h : ℝ}
    (hs : 0 < s) (hx : 1600 ≤ x)
    (hc : Scale x (-45) (s*C)) (hd : Scale x 4 (s*D))
    (he : Scale x (-62) E) (hj : Scale x (-90) (s*J))
    (hv : Scale x (-45) v) (hm : Scale x 31 M)
    (hr : Scale x (-200) R) (hh : Scale x (-200) h) :
    Scale x (-105) (fee s C D E J v M R h) := by
  have hl : Scale x (-44) (E+v) := he.add hv (by decide) (by decide)
  have h₁ := (hc.mul he).times 8 (by norm_num) (by linarith only [hx])
  have h₂ := ((hd.mul he).mul he).times 16 (by norm_num) (by linarith only [hx])
  have h₃ := (hj.mul hl).times 8 (by norm_num) (by linarith only [hx])
  have h₄ := (hj.mul hv).times 4 (by norm_num) (by linarith only [hx])
  have h₅ := (hm.sq.mul hr).times 4 (by norm_num) (by linarith only [hx])
  have h₆ := (hj.mul (hh.root (by decide : (-200:ℤ) ≤ -100 + -100))).times 8
    (by norm_num) (by linarith only [hx])
  have hw : Scale x (-118) (16*(s*D*E*E) + 8*(s*J*(E+v))) := h₂.add h₃ (by decide) (by decide)
  have ht := ((hw.add h₄ (l:=-117) (by decide) (by decide)).add h₅
    (l:=-116) (by decide) (by decide)).add h₆ (l:=-115) (by decide) (by decide)
  unfold fee differencePrice
  rw [Real.sq_sqrt hs.le,add_assoc]
  convert h₁.add ht (l:=-105) (by decide) (by decide) using 1
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
