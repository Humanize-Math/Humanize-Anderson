import Critical.MeanEnvelope
import Critical.MeanRate

/-! The projected mean closes against an estimate of the projected
covariance that can use any pointwise bound on the earlier mean. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance meanGronwallFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000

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


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}

variable {R C D M Ψ : ℝ}
local notation "n₀" => a.i.length
local notation "t₀" => a.r.logPoint 0


def PairInput (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (i : ℕ) (t D : ℝ) : Prop :=
  ∀ U : ℝ, 0 ≤ U → (∀ l ≤ i, ∀ s ∈ a.r.arc l, s ≤ t → value a P l s ≤ U) →
    weight a P i t ≤ D/a.i.length*Real.exp (-(t-a.r.logPoint 0)) +
      D*tiny a.i.length^1017 + D/a.i.length*U

structure Bounds (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ)
    (x C D M : ℝ) : Prop where
  smooth : ∀ i y, Before a j x i y → SmoothBound a P i y C
  baseline : ∀ i y, Before a j x i y → 0 ≤ level a P i y ∧ level a P i y ≤ M/a.i.length
  pair : ∀ i y, Before a j x i y → PairInput a P i y D

theorem Bounds.estimate (h : Bounds a P j x C D M) (hr : 0 < R)
    (hx : x ∈ a.r.arc j) (hy : Before a j x i y) :
    weight a P i y ≤ D/n₀*Real.exp (-(y-t₀)) + D*tiny n₀^1017 +
      D/n₀*(envelope a P j x R * growth n₀ R t₀ y) := by
  have hw := envelope_nonneg hr hx h.smooth
  refine h.pair i y hy _ (mul_nonneg hw (growth_pos ..).le) ?_
  intro l hl s hs hsy
  exact (covered hr h.smooth (hy.trans ⟨hl,hs,hsy⟩)).trans
    (mul_le_mul_of_nonneg_left (growth_mono a.i.length_pos hr hsy) hw)

theorem Bounds.integral (h : Bounds a P j x C D M) (hr : 0 < R)
    (hn : 1 ≤ n₀) (hd : 0 ≤ D) (hm : 0 ≤ M) (hx : x ∈ a.r.arc j)
    (hy : Before a j x i y) :
    value a P i y ≤ tiny n₀^505 +
      C * ∫ s in Ioc t₀ y, source n₀ R (budget D M) (envelope a P j x R)
        (tiny n₀^249*(envelope a P j x R * growth n₀ R t₀ y)) (tiny n₀^505) t₀ y s := by
  refine (h.smooth i y hy).2 _ (source_cont ..).continuousOn ?_
  intro l hl s hs hsy
  have hb := hy.trans ⟨hl,hs,hsy.le⟩
  obtain ⟨hb₀,hb₁⟩ := h.baseline l s hb
  exact charge hn hr (envelope_nonneg hr hx h.smooth) hd hm hsy.le
    (value_nonneg ..) (h.smooth l s hb).1 (covered hr h.smooth hb)
    hb₀ hb₁ (h.estimate hr hx hb)

def factor (C D M L : ℝ) := 2 * payment C (budget D M) L * Real.exp (rate C (budget D M)*L)

theorem factor_pos (hc : 0 ≤ C) (hd : 0 ≤ D) (hm : 0 ≤ M) (hl : 0 ≤ L) :
    0 < factor C D M L := by
  have hp := payment_pos hc (budget_nonneg hd hm) hl
  unfold factor
  positivity

theorem gronwall (h : Bounds a P j x C D M) (hx : x ∈ a.r.arc j) (hn : 1 ≤ n₀)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hL : x-t₀ ≤ L*n₀) (hs : 2*C*tiny n₀ ≤ 1/2) :
    value a P j x ≤ factor C D M L * tiny n₀^505 := by
  have hb := budget_nonneg hd hm
  have hr := rate_pos hc hb
  have hw := envelope_nonneg hr hx h.smooth
  have hp := payment_pos hc hb hl
  have ht := tiny_pos a.i.length_pos
  have hh : envelope a P j x (rate C (budget D M)) ≤ 2*(payment C (budget D M) L*tiny n₀^505) := by
    refine squeeze hx ?_
    intro i y hy
    exact half_share hn hc hb hw hl hy.lower ((sub_le_sub_right hy.2.2 _).trans hL)
      hs (h.integral hr hn hd hm hx hy)
  refine (covered hr h.smooth (.refl hx)).trans ((mul_le_mul hh
    (growth_bound a.i.length_pos hr hL) (growth_pos ..).le (by positivity)).trans_eq ?_)
  unfold factor
  ring

end MeanPath
end Critical.Shield.Method
