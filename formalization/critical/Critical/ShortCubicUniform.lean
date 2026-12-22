import Critical.ShortCubicCharge

/-! Uniformity over all admissible visits and cutoffs, including
the shortened arc at the last retained scale. -/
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


def CubicBudget (b : Visit (law P : Measure (Space Ω)) scope) (r : b.Retained) (K κ : ℝ) :=
  r.EndpointCosts κ ∧ ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    (1/2)/b.p.i.length ≤ r.profile j x ∧ r.profile j x ≤ K/b.p.i.length

theorem SurveyRange.cubic_budget (h : SurveyRange W φ m L B J scope rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → b.Trusted → AdmissibleRecord W φ q m L B J b.p →
      ∀ r : b.Retained, CubicBudget b r (|rates.L| *(2*Real.pi)^2) κ := by
  obtain ⟨κ,hκ,hw⟩ := Visit.Retained.Bare.eventual W φ m (L+1) B d.moving d.profiles
  refine ⟨κ,hκ,?_⟩
  by_contra hf
  rw [eventually_atTop] at hf
  have bad (n : ℕ) : ∃ b : Visit (law P : Measure (Space Ω)) scope,
      (n:ℝ) ≤ b.p.i.length ∧ b.Trusted ∧ AdmissibleRecord W φ q m L B J b.p ∧
        ∃ r : b.Retained, ¬ CubicBudget b r (|rates.L| *(2*Real.pi)^2) κ := by
    by_contra h'
    apply hf
    refine ⟨n,fun N hn b he h₀ h₁ r => ?_⟩
    subst N
    exact not_not.mp fun h'' => h' ⟨b,hn,h₀,h₁,r,h''⟩
  choose v hn ha ho step hs using bad
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨K,hK,hh⟩ := Visit.Retained.Peel.hierarchy W φ m (L+1) B d.profiles d.moving
    e.strength hz (min_le_right _ _) e.rate zero_le_one
  have hbudget : ∀ᶠ n in atTop, CubicBudget (v n) (step n) (|rates.L| *(2*Real.pi)^2) κ := by
    filter_upwards [hl.eventually hw,hl.eventually hh,h.survey hl ha K hK,
      h.lower hl ha,seed_height (le_refl 3) hb hl ho,seed_height (by decide : 3 ≤ 4) hb hl ho,
      h.charges hb d hl ha step] with n he hh hp hh' h₃ h₄ hc
    refine ⟨he _ (ho n).origin rfl (hh (step n) (ho n).origin rfl ?_ (h₃ _) (h₄ _) (hh' _)),hc⟩
    intro j hj x hx z hz'
    have hy := hj.trans (step n).prior
    have hh := (hp j hy x (scan_arc hy (retained_arc (step n) hj hx))).2
    rw [PeelPoints,retained_field (ho n).origin (step n) hj hx] at hh
    exact hh z ⟨hz'.1,hz'.2.trans (min_le_left _ _)⟩
  obtain ⟨n,hh'⟩ := hbudget.exists
  exact hs n hh'

end Critical.Shield.Method
