import Critical.JointOffFocus

/-! A nontrivial fraction of alarms on a small ball would give a
zero-profile realization of an alarm. Exclude both the probe and
approximate eigenvector branches. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B H : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {γ : ℕ → ℝ} {A E : ℕ → Set (Space Ω)}

private theorem split_cases {U V : ℕ → Prop} (h : ∀ n, U n ∨ V n) :
    (∃ η : ℕ → ℕ, StrictMono η ∧ ∀ n, U (η n)) ∨
    (∃ η : ℕ → ℕ, StrictMono η ∧ ∀ n, V (η n)) := by
  by_cases hu : ∃ᶠ n in atTop, U n
  · exact Or.inl (extraction_of_frequently_atTop hu)
  · have hv : ∀ᶠ n in atTop, V n := (not_frequently.mp hu).mono fun n hn => (h n).resolve_left hn
    exact Or.inr (extraction_of_frequently_atTop hv.frequently)

theorem Occupied.impossible (h : Occupied (supply P) (Alarm.length v) γ H A E)
    (he : ∀ n, E n ⊆ (v n).site.relaxed)
    (hH : 0 ≤ H) (a : Reference v) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hs : ∀ n, (v n).Trusted) (hc : Clipping W φ H B) (u : Family m)
    {X : ℕ → Space Ω → ℕ → ℝ} (hx : Exterior (supply P) (Alarm.length v) H A X)
    {F : ℕ → EuclideanRealL2} {bad : ℕ → ℕ → Set (Space Ω)}
    (hb : ∀ k, Cheap (supply P) (Alarm.length v) H (bad k))
    {J : ℝ} (ho : Observed hr F X bad J) (ht : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) : False := by
  obtain ⟨ρ,ω,ha,hf,hω⟩ := h.focused hH a hr hs hc u.profiles hx F hb
  have hc' := ((ho.matched h.length a.matrices).identified ht a.matrices).compact u a.matrices h.length
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  rcases split_cases (fun n => (v (ρ n)).site.see (ω n)
      ((hr _).reflects _ _ ((v _).p.r.pos _)) (he _ (hω n))) with
    ⟨t,htt,hg⟩|⟨t,htt,hg⟩
  · obtain ⟨_,_,⟨e⟩⟩ := hc'.probes (ρ ∘ t) (ω ∘ t) 0 (sub_along ha htt) (hf.sub htt)
      (fun n => Classical.choice (hg n))
    exact e.exclude ht ha.size hd (by linarith only [hh])
  · choose p hp using hg
    obtain ⟨_,_,⟨e⟩⟩ := hc'.tests (ρ ∘ t) (ω ∘ t) 0 (sub_along ha htt) (hf.sub htt) p hp
    exact e.exclude ht ha.size hd hj hJ

end Critical.Shield.Alarm.OffBall
