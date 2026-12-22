import Critical.OrdinaryCharge
import Critical.OrdinaryCourse
import Critical.OrdinaryPairBound

/-! A common envelope for the mean on both sides of each switch.
The first moment is of inverse-length order without any logarithmic factor. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance ordinaryGronwallFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {R C D M Ψ U : ℝ}
local notation "n₀" => a.i.length
local notation "t₀" => a.r.logPoint 0


structure OrderBounds (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ)
    (x C D M U : ℝ) : Prop where
  smooth : ∀ i y, Before a j x i y → SmoothBound a P i y C
  sharper : ∀ i y, Before a j x i y → OrderSmooth a P i y C U
  baseline : ∀ i y, Before a j x i y → 0 ≤ level a P i y ∧ level a P i y ≤ M/a.i.length
  pair : ∀ i y, Before a j x i y → Ordinary.PairEstimate a P i y D

theorem OrderBounds.estimate (h : OrderBounds a P j x C D M U) (hr : 0 < R)
    (hx : x ∈ a.r.arc j) (hy : Before a j x i y) :
    weight a P i y ≤ D/n₀*Real.exp (-(y-t₀)/2) + D*tiny n₀^1024 +
      D/n₀*(envelope a P j x R * growth n₀ R t₀ y) := by
  have hw := envelope_nonneg hr hx h.smooth
  refine h.pair i y hy _ (mul_nonneg hw (growth_pos ..).le) ?_
  intro l hl s hs hsy
  exact (covered hr h.smooth (hy.trans ⟨hl,hs,hsy⟩)).trans
    (mul_le_mul_of_nonneg_left (growth_mono a.i.length_pos hr hsy) hw)

theorem OrderBounds.integral (h : OrderBounds a P j x C D M U) (hr : 0 < R)
    (hn : 1 ≤ n₀) (hd : 0 ≤ D) (hm : 0 ≤ M) (hx : x ∈ a.r.arc j)
    (hy : Before a j x i y) :
    value a P i y ≤ U*n₀⁻¹ +
      C * ∫ s in Ioc t₀ y, sourceHalf n₀ R (budget D M) (envelope a P j x R)
        (tiny n₀^249*(envelope a P j x R * growth n₀ R t₀ y)) n₀⁻¹ t₀ y s := by
  rw [← div_eq_mul_inv]
  refine (h.sharper i y hy).2 _ (sourceHalf_cont ..).continuousOn ?_
  intro l hl s hs hsy
  have hb := hy.trans ⟨hl,hs,hsy.le⟩
  obtain ⟨hb₀,hb₁⟩ := h.baseline l s hb
  exact order_charge hn hr (envelope_nonneg hr hx h.smooth) hd hm hsy.le
    (value_nonneg ..) (h.smooth l s hb).1 (covered hr h.smooth hb)
    hb₀ hb₁ (h.estimate hr hx hb)

def orderFactor (C D M L U : ℝ) :=
  2 * orderPayment C (budget D M) L U * Real.exp (rate C (budget D M)*L)

theorem orderFactor_nonneg (hc : 0 ≤ C) (hd : 0 ≤ D) (hm : 0 ≤ M) (hl : 0 ≤ L) (hu : 0 ≤ U) :
    0 ≤ orderFactor C D M L U := by
  have hb := budget_nonneg hd hm
  unfold orderFactor orderPayment
  positivity

theorem order_gronwall (h : OrderBounds a P j x C D M U) (hx : x ∈ a.r.arc j) (hn : 1 ≤ n₀)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hu : 0 ≤ U) (hL : x-t₀ ≤ L*n₀) (hs : 2*C*tiny n₀ ≤ 1/2) :
    value a P j x ≤ orderFactor C D M L U / n₀ := by
  have hb := budget_nonneg hd hm
  have hr := rate_pos hc hb
  have hw := envelope_nonneg hr hx h.smooth
  have hp : 0 ≤ orderPayment C (budget D M) L U := by unfold orderPayment; positivity
  have ht := a.i.length_pos
  have hh : envelope a P j x (rate C (budget D M)) ≤ 2*(orderPayment C (budget D M) L U*n₀⁻¹) := by
    refine squeeze hx ?_
    intro i y hy
    exact order_share hu hn hc hb hw hl hy.lower ((sub_le_sub_right hy.2.2 _).trans hL)
      hs (h.integral hr hn hd hm hx hy)
  refine (covered hr h.smooth (.refl hx)).trans ((mul_le_mul hh
    (growth_bound a.i.length_pos hr hL) (growth_pos ..).le (by positivity)).trans_eq ?_)
  unfold orderFactor
  ring

end MeanPath
end Critical.Shield.Method
