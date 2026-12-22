import Critical.MeanScanOne

/-! Payment of a switch in the unprojected first-order norm.
The slot difference in L² suffices by monotonicity of probability norms. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance meanOutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan Boot Force


theorem one_limited {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
    (h : Limited (fun _ : Fin 2 => V)) : Limited (fun _ : Fin 1 => V) := by
  obtain ⟨B,hB,he⟩ := h.size
  exact ⟨fun _ => h.meas 0,B,hB,fun _ => he 0⟩

theorem jump_charge_one {n C : ℝ} (hn : 1 ≤ n) (hC : 1 ≤ C) (h : v.p.Origin W φ L B)
    (p : Post v.p v.j (decision v))
    (hs : SlotBound (supply P) (incoming v) (decision v) 2 C)
    (hd : Force.Changes (supply P) (courseField v.p (v.j+1) (decision v)) (incoming v)
      (decision v) 2 (n^(-6:ℝ))) :
    Height (n := 1) (decision v) (replaceCost 1 C 1 * tiny n^3072)
      (fun z => tensor (supply P) (courseField v.p (v.j+1) (decision v)) (decision v) z -
        tensor (supply P) (incoming v) (decision v) z) := by
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  rw [← tiny_3072 hp] at hd
  have hs' : SlotBound (supply P) (incoming v) (decision v) 1 C := by
    refine ⟨hs.positive,hs.meas,?_⟩
    intro u
    exact (eLpNorm_le_eLpNorm_of_exponent_le (μ := supply P) (by norm_num : ((1:ℕ):ℝ≥0∞) ≤ ((2:ℕ):ℝ≥0∞))
      (hs.meas u).aestronglyMeasurable).trans (hs.bound u)
  have hd' : Force.Changes (supply P) (courseField v.p (v.j+1) (decision v)) (incoming v)
      (decision v) 1 (tiny n^3072) := by
    intro u
    exact (eLpNorm_le_eLpNorm_of_exponent_le (μ := supply P) (by norm_num : ((1:ℕ):ℝ≥0∞) ≤ ((2:ℕ):ℝ≥0∞))
      ((slot_meas (p.measurable h) _ u).sub (hs.meas u)).aestronglyMeasurable).trans (hd u)
  have hc := hs'.difference (slot_meas (p.measurable h) _) (by decide)
    (by positivity : 0 ≤ tiny n^3072) ((pow_le_one₀ ht.le (tiny_small hn)).trans hC) hd'
  have he : replaceCost 1 C (tiny n^3072) = replaceCost 1 C 1 * tiny n^3072 := by
    unfold replaceCost
    ring
  rwa [he] at hc

private theorem lower_one {F : Ends (Fin 1) → ℂ} {C K η : ℝ} (h : Spread γ (Real.exp x) C F)
    (hC : 0 ≤ C) (hK : C ≤ K) (hη : η ≤ γ) : Spread η (Real.exp x) K F := by
  intro z i j
  have hk := hC.trans hK
  exact (h z i j).trans (mul_le_mul
    (div_le_div_of_nonneg_right hK (by positivity))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hη
      (div_nonneg dist_nonneg (Real.exp_pos _).le)))) (Real.exp_pos _).le (by positivity))

theorem outgoing_charge_one (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ n in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → v.p.i.length = n →
      v.p.safe (supply P) v.j →
      let X := decision v
      radiusTime X * loadAt (supply P) (courseField v.p (v.j+1) X) 1 X ≤
        radiusTime X * loadAt (supply P) (courseField v.p v.j X) 1 X + n⁻¹ := by
  obtain ⟨C,hC,hslot⟩ := incoming_slots q
  obtain ⟨K,γ,hK,hγ,hout⟩ := outgoing_one W φ m L B hm
  obtain ⟨A,κ,hA,hκ,hin⟩ := scan_one W φ m L B hm
  have hb : 0 ≤ max K A := le_max_of_le_left hK
  filter_upwards [hslot,hout,hin,completed_slots q,eventually_ge_atTop (1:ℝ),
    Spread.weighted_one (add_nonneg hb hb)
      (replaceCost_nonneg 1 (zero_le_one.trans hC) zero_le_one) (lt_min hγ hκ)
      (by decide : 512+5 ≤ 3072) le_rfl] with n h₁ h₂ h₃ h₄ hn h₅
  intro s v ho he hs X
  obtain ⟨hS,hπ⟩ := h₁ (v := v) ho he
  obtain ⟨⟨p⟩,hp⟩ := h₂ ho he v.j v.inside (decision_time v)
  have hc := jump_charge_one hn hC ho p hS (h₄ (v := v) ho he hs hπ p)
  have hi := h₃ ho he (full v) v.j le_rfl _ (at_decision v)
  have hw := (lower_one hp hK (le_max_left K A) (min_le_left γ κ)).diff
    (lower_one hi hA (le_max_right K A) (min_le_right γ κ))
  have hd := h₅ hw hc
  rw [tiny_512 (zero_lt_one.trans_le hn)] at hd
  have hl := (full v).limited ho (le_refl v.j) (at_decision v)
  rw [track_field (full v) ho (le_refl v.j) (at_decision v),add_comm _ n⁻¹]
  refine (mul_le_mul_of_nonneg_left (loadAt_tri (n := 1) (one_limited (p.limited ho v.inside)) (one_limited hl)
    (supply P) X) (pos X).le).trans ?_
  rw [mul_add]
  exact add_le_add hd le_rfl


end Critical.Shield.Alarm.OffBall.Source
