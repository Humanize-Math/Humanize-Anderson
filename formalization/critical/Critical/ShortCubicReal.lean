import Critical.ShortCubicEnvelope
import Critical.ShortCubicJumps

/-! Running the third-order transport estimate on the actual masked
fields before the retained cut. -/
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




open Alarm.Mass.Force.Mean
local notation "K₀" => (|rates.L| *(2*Real.pi)^2)

theorem SurveyRange.third_track (h : SurveyRange W φ m L B J scope rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → b.Trusted → AdmissibleRecord W φ q m L B J b.p →
      ∀ (r : b.Retained) (z : Record.Box), b.p.a = HeatVectors.a z →
      (∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        (1/2)/N ≤ r.profile j t ∧ r.profile j t ≤ K₀/N) ∧
      Tree.Track μ₀ z (fun j => r.field j ∘ r.restrictArc j)
        (fun j => r.velocity j ∘ r.restrictArc j) r.logRadius r.k
        (1+6*K₀^2) (Tree.bulk C K₀ N) (Tree.memory C N (r.logRadius 0))
        ((1+12*K₀)*tiny N^2048) := by
  obtain ⟨κ,hκ,hw⟩ := h.cubic_budget hb d
  have hk : 0 ≤ K₀ := by positivity
  obtain ⟨C,hC,hc⟩ := Tree.within hκ hk
  have hs := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  refine ⟨C,hC,?_⟩
  filter_upwards [hw,hc,Tree.initial_small hκ,
    hs.eventually (eventually_ge_atTop (2*Real.pi)),
    h.cubic_jumps d (le_refl 2) (by decide),h.cubic_jumps d (by decide : 2 ≤ 3) (by decide),
    eventually_ge_atTop (1:ℝ)] with N hu he hi hπ h₂ h₃ hN
  intro b hlen ht hr r z hz
  subst N
  obtain ⟨hw,hq⟩ := hu b rfl ht hr r
  have ho := hr.origin
  have hl {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :=
    r.small_radii ho hπ hj ht
  have hp := small_pos b.p.i.length
  have hp' := tiny_pos b.p.i.length_pos
  have hj {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      Inputs (r.field j t) (r.velocity j t) (HeatVectors.a z) t := by
    rw [← hz]; exact r.inputs ho hj ht
  have hq' {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      PairHeat.charge μ₀ (r.field j t) ≤ K₀ :=
    (hq j hj t ht).2.trans (div_le_self hk hN)
  refine ⟨hq,fun j he => r.actual_segment ho he,r.ordered,?_,?_,?_,?_⟩
  · unfold Tree.bulk Tree.memory; exact ⟨by positivity,by positivity,by positivity⟩
  · have hx := left_mem_Icc.mpr (r.ordered 0 (Nat.zero_le _))
    rw [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same hx]
    exact hi (hj (Nat.zero_le _) hx) (r.stationary ho d.moving (Nat.zero_le _) hx)
      (Real.exp_le_one_iff.mp (hl (Nat.zero_le _) hx).1) (hq' (Nat.zero_le _) hx)
      (hw 0 (Nat.zero_le _) _ hx)
  · intro j hje t hx
    have hh := Ioo_subset_Icc_self hx
    obtain ⟨h₁,h₂⟩ := hl hje hh
    have hn := he (z := z) (s := r.logRadius 0) (μ := μ₀)
      (r.actual_segment ho hje) hx h₁ h₂
    simp only [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same hh] at hn ⊢
    exact hn (hj hje hh) (OffBall.Source.field_real r ho hje hh)
      (r.stationary ho d.moving hje hh) (hq j hje t hh).2 (hw j hje t hh)
  · intro j hje t
    have h₁ := r.incoming hje
    have h₀ := r.outgoing hje
    simp only [t,Function.comp_apply,Visit.Retained.restrictArc,fixTime_same h₁,fixTime_same h₀]
    exact Tree.jump (hj hje.le h₁) (hj hje h₀) (Real.exp_le_one_iff.mp (hl hje.le h₁).1)
      (hq' hje.le h₁) (hq' hje h₀) (h₂ b rfl ht r j hje) (h₃ b rfl ht r j hje)

end Critical.Shield.Method
