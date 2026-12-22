import PaperAlignment.PrefixLogIntegral
import PaperAlignment.PrefixLogInput

/-! Gronwall at the logarithmic scale with the positive integrating factor
from the prefix of the original mesh. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance prefixLogGronwallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000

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



open Force.Mean.LogBound (firstRate)

theorem log_covered (hr : 0 < R)
    (h : ∀ i y, Before a j x i y → LogSmoothBound a P i y C)
    (hi : Before a j x i y) : value a P i y ≤ envelope a P j x R * growth n₀ R t₀ y := by
  have hb : BddAbove (scores a P j x R) := by
    refine ⟨tiny n₀^249,?_⟩
    rintro z ⟨l,s,hs,rfl⟩
    exact (div_le_self (value_nonneg ..) (growth_one a.i.length_pos hr hs.lower)).trans
      (h l s hs).1
  exact (div_le_iff₀ (growth_pos ..)).mp (le_csSup hb (mem_scores P R hi))

theorem log_envelope_nonneg (hr : 0 < R) (hx : x ∈ a.r.arc j)
    (h : ∀ i y, Before a j x i y → LogSmoothBound a P i y C) :
    0 ≤ envelope a P j x R :=
  nonneg_of_mul_nonneg_left ((value_nonneg ..).trans (log_covered hr h (.refl hx))) (growth_pos ..)


structure LogBounds (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ)
    (x C D M : ℝ) : Prop where
  smooth : ∀ i y, Before a j x i y → LogSmoothBound a P i y C
  baseline : ∀ i y, Before a j x i y → 0 ≤ level a P i y ∧ level a P i y ≤ M/a.i.length
  pair : ∀ i y, Before a j x i y → LogPairInput a P i y D

theorem LogBounds.estimate (h : LogBounds a P j x C D M) (hr : 0 < R)
    (hx : x ∈ a.r.arc j) (hy : Before a j x i y) :
    weight a P i y ≤ D/n₀*Real.exp (-(y-t₀)) + D*Mean.LogBound.budget n₀ 1024 +
      D/n₀*(envelope a P j x R * growth n₀ R t₀ y) := by
  have hw := log_envelope_nonneg hr hx h.smooth
  refine h.pair i y hy _ (mul_nonneg hw (growth_pos ..).le) ?_
  intro l hl s hs hsy
  exact (log_covered hr h.smooth (hy.trans ⟨hl,hs,hsy⟩)).trans
    (mul_le_mul_of_nonneg_left (growth_mono a.i.length_pos hr hsy) hw)

theorem LogBounds.integral (h : LogBounds a P j x C D M) (hr : 0 < R)
    (hn : 1 ≤ n₀) (hd : 0 ≤ D) (hm : 0 ≤ M) (hx : x ∈ a.r.arc j)
    (hy : Before a j x i y) :
    value a P i y ≤ firstRate n₀ +
      C * ∫ s in Ioc t₀ y, source n₀ R (budget D M) (envelope a P j x R)
        (tiny n₀^249*(envelope a P j x R * growth n₀ R t₀ y)) (firstRate n₀) t₀ y s := by
  refine (h.smooth i y hy).2 _ (source_cont ..).continuousOn ?_
  intro l hl s hs hsy
  have hb := hy.trans ⟨hl,hs,hsy.le⟩
  obtain ⟨hb₀,hb₁⟩ := h.baseline l s hb
  exact log_charge hn hr (log_envelope_nonneg hr hx h.smooth) hd hm hsy.le
    (value_nonneg ..) (h.smooth l s hb).1 (log_covered hr h.smooth hb)
    hb₀ hb₁ (h.estimate hr hx hb)



theorem log_gronwall (h : LogBounds a P j x C D M) (hx : x ∈ a.r.arc j) (hn : 1 ≤ n₀)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hL : x-t₀ ≤ L*n₀) (hs : 2*C*tiny n₀ ≤ 1/2) :
    value a P j x ≤ factor C D M L * firstRate n₀ := by
  have hb := budget_nonneg hd hm
  have hr := rate_pos hc hb
  have hw := log_envelope_nonneg hr hx h.smooth
  have hp := payment_pos hc hb hl
  have ht := tiny_pos a.i.length_pos
  have h₀ := (inv_nonneg.mpr a.i.length_pos.le).trans (Mean.LogBound.inv_rate hn)
  have hh : envelope a P j x (rate C (budget D M)) ≤ 2*(payment C (budget D M) L*firstRate n₀) := by
    refine squeeze hx ?_
    intro i y hy
    exact log_half_share hn hc hb hw hl hy.lower ((sub_le_sub_right hy.2.2 _).trans hL)
      hs (h.integral hr hn hd hm hx hy)
  refine (log_covered hr h.smooth (.refl hx)).trans ((mul_le_mul hh
    (growth_bound a.i.length_pos hr hL) (growth_pos ..).le (by positivity)).trans_eq ?_)
  unfold factor
  ring

end MeanPath
end Critical.Shield.Method
