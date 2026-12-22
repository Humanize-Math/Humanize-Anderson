import Critical.RadialScalar

/-! The sum of the jumps of the scaled constant mode can be paid
from a single coupling squared over the entire mesh. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance radialJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan Boot Force


private theorem weaken_spread {F : Ends (Fin 1) → ℂ} {C K η : ℝ} (h : Spread γ (Real.exp x) C F)
    (hC : 0 ≤ C) (hK : C ≤ K) (hη : η ≤ γ) : Spread η (Real.exp x) K F := by
  intro z i j
  have hk := hC.trans hK
  exact (h z i j).trans (mul_le_mul
    (div_le_div_of_nonneg_right hK (by positivity))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hη
      (div_nonneg dist_nonneg (Real.exp_pos _).le)))) (Real.exp_pos _).le (by positivity))

theorem outgoing_scalar (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ n in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → v.p.i.length = n →
      v.p.safe (supply P) v.j →
      let X := decision v
      |heightAt v.p P (v.j+1) X - heightAt v.p P v.j X| ≤ (n⁻¹)^3 := by
  obtain ⟨C,hC,hslot⟩ := incoming_slots q
  obtain ⟨K,γ,hK,hγ,hout⟩ := outgoing_one W φ m L B hm
  obtain ⟨A,κ,hA,hκ,hin⟩ := scan_one W φ m L B hm
  have hb : 0 ≤ max K A := le_max_of_le_left hK
  filter_upwards [hslot,hout,hin,completed_slots q,eventually_ge_atTop (1:ℝ),
    Spread.weighted_one (add_nonneg hb hb)
      (replaceCost_nonneg 1 (zero_le_one.trans hC) zero_le_one) (lt_min hγ hκ)
      (by decide : 1536+5 ≤ 3072) le_rfl] with n h₁ h₂ h₃ h₄ hn h₅
  intro s v ho he hs X
  obtain ⟨hS,hπ⟩ := h₁ (v := v) ho he
  obtain ⟨⟨p⟩,hp⟩ := h₂ ho he v.j v.inside (decision_time v)
  have hc := jump_charge_one hn hC ho p hS (h₄ (v := v) ho he hs hπ p)
  have hi := h₃ ho he (full v) v.j le_rfl _ (at_decision v)
  have hw := (weaken_spread hp hK (le_max_left K A) (min_le_left γ κ)).diff
    (weaken_spread hi hA (le_max_right K A) (min_le_right γ κ))
  have hd := h₅ hw hc
  have hl := (full v).limited ho (le_refl v.j) (at_decision v)
  have he' : tiny n^1536 = (n⁻¹)^3 := by
    rw [← tiny_512 (zero_lt_one.trans_le hn),← pow_mul]
  rw [he'] at hd
  rw [heightAt,heightAt,track_field (full v) ho (le_refl v.j) (at_decision v),
    ← mul_sub,abs_mul,abs_of_pos (pos X)]
  exact (mul_le_mul_of_nonneg_left (Mean.change_le_range (supply P) X
    (one_limited (p.limited ho v.inside)) (one_limited hl)) (pos X).le).trans hd

end Critical.Shield.Alarm.OffBall.Source
