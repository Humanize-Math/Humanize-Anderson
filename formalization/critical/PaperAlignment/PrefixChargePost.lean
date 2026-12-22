import PaperAlignment.PrefixChargeArc
import Critical.PairPostComplete

/-! Bound the *jump* in the scalar variance at every scheduled change,
including the outgoing side of the final decision. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance paperPostChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan Boot Force

theorem post_charge_inputs (p : Post a j x) (h : a.Origin W φ L B) (hj : j < a.r.k) :
    let V := courseField a (j+1) x
    Inputs V (fun z => V z * connector a.a x * V z) a.a x := by
  intro V
  have hm := p.measurable h
  have hs (z : Space Ω) (u w : UnitTorusL2) :
      ⟪V z u,w⟫_ℂ = ⟪u,V z w⟫_ℂ := by
    unfold V
    rw [p.field h]
    exact (p.medium z).symm_eff u w
  obtain ⟨_,C,hC,hb⟩ := p.limited h hj
  have h₀ (z : Space Ω) : ‖V z‖ ≤ C := hb 0 z
  refine ⟨⟨hm _,⟨C,h₀⟩,fun z => hs z _ _⟩,
    ⟨?_,⟨C * ‖connector a.a x‖ * C,?_⟩,?_⟩,hm,hs,fun _ => rfl⟩
  · exact measurable_operator_apply_random V hm
      ((connector a.a x).measurable.comp (hm _))
  · intro z
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h₀ z) (norm_nonneg _)))
      (h₀ z) (norm_nonneg _) (by positivity))
  · intro z
    simp only [ContinuousLinearMap.mul_apply,hs,connector_symm]

theorem post_variance_jump (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ n in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → v.p.i.length = n →
      v.p.safe (supply P) v.j →
      let X := decision v
      |prefixVariance P v.p (v.j+1) X - prefixVariance P v.p v.j X| ≤ n⁻¹*tiny n := by
  obtain ⟨C,hC,hslot⟩ := incoming_slots q
  obtain ⟨K,γ,hK,hγ,hout⟩ := outgoing_spread W φ m L B hm
  obtain ⟨A,κ,hA,hκ,hin⟩ := scan_spread W φ m L B hm
  have hb : 0 ≤ max K A := le_max_of_le_left hK
  filter_upwards [hslot,hout,hin,completed_slots q,eventually_ge_atTop (1:ℝ),
    Spread.weighted (add_nonneg hb hb)
      (replaceCost_nonneg 2 (zero_le_one.trans hC) zero_le_one) (lt_min hγ hκ)
      le_rfl (by decide) (by decide : 513+5 ≤ 3072) le_rfl] with n h₁ h₂ h₃ h₄ hn h₅
  intro s v ho he hs X
  obtain ⟨hS,hπ⟩ := h₁ (v := v) ho he
  obtain ⟨⟨p⟩,hp⟩ := h₂ ho he v.j v.inside (decision_time v)
  have hc := jump_charge hn hC ho p hS (h₄ (v := v) ho he hs hπ p)
  have hi := h₃ ho he (full v) v.j le_rfl _ (at_decision v)
  have hw := (lower_rate hp hK (le_max_left K A) (min_le_left γ κ)).diff
    (lower_rate hi hA (le_max_right K A) (min_le_right γ κ))
  have hd := h₅ hw hc
  rw [scaling,show (2*2-4:ℕ) = 0 by decide,pow_zero,mul_one,pow_succ _ 512,
    tiny_512 (zero_lt_one.trans_le hn)] at hd
  rw [prefixVariance,prefixVariance,track_field (full v) ho (le_refl v.j) (at_decision v)]
  exact (Track.charge_range_bound (P:=P) (post_charge_inputs p ho v.inside)
    ((full v).mean_inputs ho (le_refl v.j) (at_decision v)) X).trans hd

end Critical.Shield.Alarm.OffBall.Source
