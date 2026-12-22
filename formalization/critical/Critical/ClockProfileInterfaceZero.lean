import Critical.ClockProfileZero
import Critical.MeanOne

/-! The first-cumulant interface estimate supplies the zero-mode jump. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical

theorem PeelControl.jump_zero (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j < r.k, let x := r.logRadius (j+1)
        |TwoLoop.Physical.amplitude r (j+1) x - TwoLoop.Physical.amplitude r j x| ≤ 1/N^5 := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by decide : 0 < 1) (by decide)
  have hw := Spread.weighted_one (add_nonneg hC hC)
    (replaceCost_nonneg 1 zero_le_one zero_le_one) hκ
    (by decide : 2560+5 ≤ 3072) le_rfl
  filter_upwards [h.slot_windows (scope := scope),hp,hw,eventually_ge_atTop (1:ℝ)] with N hs hp hw hN
  intro b hb hh r j hj x
  subst N
  have ho := hh.1.origin
  have pr := hp r ho rfl (hs b rfl hh r)
  have h₁ := pr.kernel _ hj.le _ (r.incoming hj)
  have h₂ := pr.kernel _ hj _ (r.outgoing hj)
  have hu := hw (h₂.diff h₁) ((pr.slots _ hj.le _ (r.incoming hj)).1.jump
    (pr.slots _ hj _ (r.outgoing hj)).1 (by decide) hN (pr.changes j hj))
  rw [mul_comm,tiny_fifth b.p.i.length_pos] at hu
  exact zero_price (r.inputs ho hj (r.outgoing hj)) (r.inputs ho hj.le (r.incoming hj)) hu


theorem PeelControl.zero_budget (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j < r.k, let x := r.logRadius (j+1)
        |TwoLoop.Physical.amplitude r (j+1) x - TwoLoop.Physical.amplitude r j x| ≤ 1/N^4 := by
  obtain ⟨K,hk⟩ := eventually_atTop.mp (h.jump_zero (scope := scope) d)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (1:ℝ)] with N hN hn
  intro b hb hh r j hj x
  exact (hk _ (hN.trans hb) b rfl hh r j hj).trans
    (one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_left₀ (zero_le_one.trans hn) hb 4).trans
        (pow_le_pow_right₀ (hn.trans hb) (by decide))))

end Critical.Shield.Method
