import Critical.TransitBalanceAnchor

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance transitBalanceRandomInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {ρ J : ℝ}


theorem priced_random (h : SpeedAnchors W φ (L+1) B step ρ) (hr : Reference v)
    (ho : ∀ n, (v n).p.Origin W φ (L+1) B) (hl : Tendsto (length v) atTop atTop)
    (he : ∀ n, WideRecord W φ m L B J (v n).p) (hp : ρ < 1/2) :
    ∃ H : ℕ → ℝ, Fades (length v) ρ H ∧ ∀ᶠ n in atTop, 0 ≤ H n ∧
      (step n).RandomTerms (coefficient (hr.G n)) (H n) := by
  obtain ⟨_,e,he₁,hc⟩ := h
  obtain ⟨d,_,hd,_,h₀,_⟩ := projected_prices step hl hr he hp
  let H := fun n => max (max (32*e n) (d n)) (max (1/length v n) (Mass.rate 2 0 (length v n)))
  have ht : Fades (length v) ρ H := ((he₁.scale 32).join hd hl).join
    ((Fades.inv hl (by linarith only [hp]) 1).join (Fades.massRate hl hp 2 0) hl) hl
  have hu := ht.scale 12
  have hv := hu.scale (meanScale q.setup.loss.K (1200/β))
  obtain ⟨R,hR,ht'⟩ := scalar_small
  refine ⟨_,hv,?_⟩
  filter_upwards [hc,h₀,Visit.Retained.cut_small step ho hl,
    hu.plain.eventually (ge_mem_nhds zero_lt_one),Visit.Retained.notch_uniform step ho hl,
    (Visit.Retained.cut_zero step ho hl).eventually (ge_mem_nhds hR)] with n hn hd' h₁ h₂ h₃ h₄
  have hh : 32*e n ≤ H n := (le_max_left _ _).trans (le_max_left _ _)
  have he' : d n ≤ H n := (le_max_right _ _).trans (le_max_left _ _)
  have hp := hd'.1.trans he'
  have ha := (hn.2.tensors (ho n) (fun _ hy => ht' _ (Mass.pos _) (hy.trans h₄))).mono hh
  have hm : (step n).Matched (coefficient (hr.G n)) (H n) :=
    ⟨hd'.2.1,fun x hx => (hd'.2.2 x hx).trans he'⟩
  have hj : (step n).Notches (H n) :=
    h₃ hp h₂ ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) ha
  have hk := meanScale_lower q.setup.loss.pos.le (div_nonneg (by norm_num : (0:ℝ) ≤ 1200) q.beta.le)
  exact ⟨mul_nonneg (zero_le_one.trans hk) (by positivity),ha.random (ho n) hp h₂ hm hj h₁⟩


theorem priced_guarded (h : SpeedAnchors W φ (L+1) B step ρ) (hr : Reference v)
    (ho : ∀ n, (v n).p.Origin W φ (L+1) B) (hl : Tendsto (length v) atTop atTop)
    (hrec : ∀ n, WideRecord W φ m L B J (v n).p) (hp : ρ < 1/2) :
    ∃ H : ℕ → ℝ, Fades (length v) ρ H ∧ ∀ᶠ n in atTop,
      (step n).Guarded (coefficient (hr.G n)) (H n/length v n) := by
  obtain ⟨e,he,hc⟩ := priced_random h hr ho hl hrec hp
  obtain ⟨_,d,_,hd,_,h₀⟩ := projected_prices step hl hr hrec hp
  have ht := ((he.scale 6).join (he.scale (12*(1200/β))) hl).join
    (hd.scale (3*(1200/β)^2)) hl
  refine ⟨_,ht,?_⟩
  filter_upwards [hc,h₀] with n hn hd'
  exact hn.2.guarded hd'.1 hd'.2 ((le_max_left _ _).trans
    (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)

end Critical.Shield.Alarm.OffBall.Source.Mark

