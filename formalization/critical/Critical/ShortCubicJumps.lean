import Critical.ShortCubicUniform

/-! The unprojected second and third insertion jumps can use the
full N⁻⁶ estimate before interpolation. We reserve N⁻⁴ for each
site, much less than the smooth-time remainder after summation. -/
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



theorem SurveyRange.cubic_jumps (h : SurveyRange W φ m L B J scope rates e)
    (d : Family m) {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 4) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → b.Trusted →
      ∀ r : b.Retained, ∀ j < r.k, let x := r.logRadius (j+1)
        rangeAt μ₀ (r.field (j+1) x) (r.field j x) n x ≤ tiny N^2048 * scaling n x := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨K,hK,hs⟩ := Visit.Retained.Peel.estimates W φ m (L+1) B
    e.strength (min_le_right e.z 1) e.rate
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by omega : 0 < n) hu
  have hw := Spread.weighted (add_nonneg hC hC)
    (replaceCost_nonneg n zero_le_one zero_le_one) hκ hn hu (by decide : 2048+5 ≤ 3072) le_rfl
  filter_upwards [hs,hp,hw,h.estimates K hK,eventually_ge_atTop (1:ℝ)] with N hs hp hw he hN
  intro b hb hh r j hj x
  subst N
  have ho := (h.record _ b.allowed).origin
  have hc : r.Peel e.f (min e.z 1) K e.c := by
    intro l hl u hu z hz'
    have h₀ := hl.trans r.prior
    have h₁ := scan_arc h₀ (retained_arc r hl hu)
    have h₂ := (he b.p rfl b.allowed l (h₀.trans_lt b.inside)
      (fun i hi => hh _ (hi.trans_le h₀)) u h₁).2
    rw [PeelPoints,retained_field ho r hl hu] at h₂
    exact h₂ z ⟨hz'.1,hz'.2.trans (min_le_left _ _)⟩
  have pr := hp r ho rfl (hs r ho rfl hc)
  have h₁ := pr.kernel _ hj.le _ (r.incoming hj)
  have h₂ := pr.kernel _ hj _ (r.outgoing hj)
  exact hw (h₂.diff h₁) ((pr.slots _ hj.le _ (r.incoming hj)).1.jump
    (pr.slots _ hj _ (r.outgoing hj)).1 (by omega) hN (pr.changes j hj))

end Critical.Shield.Method
