import Critical.PairPostJump
import Critical.PairPrefixTail

/-! Integrated post-insertion charge. No concentration estimate on the
outgoing field is needed in this step. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance pairPostRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan Boot Force

theorem jump_charge {n C : ℝ} (hn : 1 ≤ n) (hC : 1 ≤ C) (h : v.p.Origin W φ L B)
    (p : Post v.p v.j (decision v))
    (hs : SlotBound (supply P) (incoming v) (decision v) 2 C)
    (hd : Force.Changes (supply P) (courseField v.p (v.j+1) (decision v)) (incoming v)
      (decision v) 2 (n^(-6:ℝ))) :
    Height (n := 2) (decision v) (replaceCost 2 C 1 * tiny n^3072)
      (fun z => tensor (supply P) (courseField v.p (v.j+1) (decision v)) (decision v) z -
        tensor (supply P) (incoming v) (decision v) z) := by
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  rw [← tiny_3072 hp] at hd
  have hc := hs.difference (slot_meas (p.measurable h) _) (by decide)
    (by positivity : 0 ≤ tiny n^3072) ((pow_le_one₀ ht.le (tiny_small hn)).trans hC) hd
  have he : replaceCost 2 C (tiny n^3072) = replaceCost 2 C 1 * tiny n^3072 := by
    unfold replaceCost
    ring
  rwa [he] at hc

theorem outgoing_charge (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ n in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → v.p.i.length = n →
      v.p.safe (supply P) v.j →
      let X := decision v
      loadAt (supply P) (courseField v.p (v.j+1) X) 2 X ≤
        loadAt (supply P) (courseField v.p v.j X) 2 X + n⁻¹ := by
  obtain ⟨C,hC,hslot⟩ := incoming_slots q
  obtain ⟨K,γ,hK,hγ,hout⟩ := outgoing_spread W φ m L B hm
  obtain ⟨A,κ,hA,hκ,hin⟩ := scan_spread W φ m L B hm
  have hb : 0 ≤ max K A := le_max_of_le_left hK
  filter_upwards [hslot,hout,hin,completed_slots q,eventually_ge_atTop (1:ℝ),
    Spread.weighted (add_nonneg hb hb)
      (replaceCost_nonneg 2 (zero_le_one.trans hC) zero_le_one) (lt_min hγ hκ)
      le_rfl (by decide) (by decide : 512+5 ≤ 3072) le_rfl] with n h₁ h₂ h₃ h₄ hn h₅
  intro s v ho he hs X
  obtain ⟨hS,hπ⟩ := h₁ (v := v) ho he
  obtain ⟨⟨p⟩,hp⟩ := h₂ ho he v.j v.inside (decision_time v)
  have hc := jump_charge hn hC ho p hS (h₄ (v := v) ho he hs hπ p)
  have hi := h₃ ho he (full v) v.j le_rfl _ (at_decision v)
  have hw := (lower_rate hp hK (le_max_left K A) (min_le_left γ κ)).diff
    (lower_rate hi hA (le_max_right K A) (min_le_right γ κ))
  have hd := h₅ hw hc
  rw [scaling,show (2*2-4:ℕ) = 0 by decide,pow_zero,mul_one,tiny_512 (zero_lt_one.trans_le hn)] at hd
  have hl := (full v).limited ho (le_refl v.j) (at_decision v)
  rw [track_field (full v) ho (le_refl v.j) (at_decision v),add_comm _ n⁻¹]
  exact (loadAt_tri (p.limited ho v.inside) hl (supply P) X).trans (add_le_add hd le_rfl)

end Critical.Shield.Alarm.OffBall.Source
