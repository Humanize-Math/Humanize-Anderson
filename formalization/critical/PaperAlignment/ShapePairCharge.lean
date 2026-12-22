import Critical.MeanLeft
import Critical.PairPostComplete
import PaperAlignment.ShapePairScan

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance segChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan Boot Force


theorem segment_outgoing_charge (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ n in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → v.p.i.length = n →
      v.p.safe (supply P) v.j →
      let X := decision v
      loadAt (supply P) (courseField v.p (v.j+1) X) 2 X ≤
        loadAt (supply P) (courseField v.p v.j X) 2 X + n⁻¹ := by
  obtain ⟨C,hC,hslot⟩ := incoming_slots q
  obtain ⟨K,γ,hK,hγ,hout⟩ := segment_outgoing_spread W φ χ m L B hm
  obtain ⟨A,κ,hA,hκ,hin⟩ := segment_scan_spread W φ χ m L B hm
  have hb : 0 ≤ max K A := le_max_of_le_left hK
  filter_upwards [hslot,hout,hin,completed_slots q,eventually_ge_atTop (1:ℝ),
    Spread.weighted (add_nonneg hb hb)
      (replaceCost_nonneg 2 (zero_le_one.trans hC) zero_le_one) (lt_min hγ hκ)
      le_rfl (by decide) (by decide : 512+5 ≤ 3072) le_rfl] with n h₁ h₂ h₃ h₄ hn h₅
  intro t₀ ht₀ s v ho he hs X
  obtain ⟨hS,hπ⟩ := h₁ (v := v) ho he
  obtain ⟨⟨p⟩,hp⟩ := h₂ ht₀ ho he v.j v.inside (decision_time v)
  have hc := jump_charge hn hC ho p hS (h₄ (v := v) ho he hs hπ p)
  have hi := h₃ ht₀ ho he (full v) v.j le_rfl _ (at_decision v)
  have hw := (lower_rate hp hK (le_max_left K A) (min_le_left γ κ)).diff
    (lower_rate hi hA (le_max_right K A) (min_le_right γ κ))
  have hd := h₅ hw hc
  rw [scaling,show (2*2-4:ℕ) = 0 by decide,pow_zero,mul_one,tiny_512 (zero_lt_one.trans_le hn)] at hd
  have hl := (full v).limited ho (le_refl v.j) (at_decision v)
  rw [track_field (full v) ho (le_refl v.j) (at_decision v),add_comm _ n⁻¹]
  exact (loadAt_tri (p.limited ho v.inside) hl (supply P) X).trans (add_le_add hd le_rfl)

private theorem seg_lower_one {F : Ends (Fin 1) → ℂ} {C K η : ℝ} (h : Spread γ (Real.exp x) C F)
    (hC : 0 ≤ C) (hK : C ≤ K) (hη : η ≤ γ) : Spread η (Real.exp x) K F := by
  intro z i j
  have hk := hC.trans hK
  exact (h z i j).trans (mul_le_mul
    (div_le_div_of_nonneg_right hK (by positivity))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hη
      (div_nonneg dist_nonneg (Real.exp_pos _).le)))) (Real.exp_pos _).le (by positivity))

theorem segment_outgoing_charge_one (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ n in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → v.p.i.length = n →
      v.p.safe (supply P) v.j →
      let X := decision v
      radiusTime X * loadAt (supply P) (courseField v.p (v.j+1) X) 1 X ≤
        radiusTime X * loadAt (supply P) (courseField v.p v.j X) 1 X + n⁻¹ := by
  obtain ⟨C,hC,hslot⟩ := incoming_slots q
  obtain ⟨K,γ,hK,hγ,hout⟩ := segment_outgoing_one W φ χ m L B hm
  obtain ⟨A,κ,hA,hκ,hin⟩ := segment_scan_one W φ χ m L B hm
  have hb : 0 ≤ max K A := le_max_of_le_left hK
  filter_upwards [hslot,hout,hin,completed_slots q,eventually_ge_atTop (1:ℝ),
    Spread.weighted_one (add_nonneg hb hb)
      (replaceCost_nonneg 1 (zero_le_one.trans hC) zero_le_one) (lt_min hγ hκ)
      (by decide : 512+5 ≤ 3072) le_rfl] with n h₁ h₂ h₃ h₄ hn h₅
  intro t₀ ht₀ s v ho he hs X
  obtain ⟨hS,hπ⟩ := h₁ (v := v) ho he
  obtain ⟨⟨p⟩,hp⟩ := h₂ ht₀ ho he v.j v.inside (decision_time v)
  have hc := jump_charge_one hn hC ho p hS (h₄ (v := v) ho he hs hπ p)
  have hi := h₃ ht₀ ho he (full v) v.j le_rfl _ (at_decision v)
  have hw := (seg_lower_one hp hK (le_max_left K A) (min_le_left γ κ)).diff
    (seg_lower_one hi hA (le_max_right K A) (min_le_right γ κ))
  have hd := h₅ hw hc
  rw [tiny_512 (zero_lt_one.trans_le hn)] at hd
  have hl := (full v).limited ho (le_refl v.j) (at_decision v)
  rw [track_field (full v) ho (le_refl v.j) (at_decision v),add_comm _ n⁻¹]
  refine (mul_le_mul_of_nonneg_left (loadAt_tri (n := 1) (one_limited (p.limited ho v.inside)) (one_limited hl)
    (supply P) X) (pos X).le).trans ?_
  rw [mul_add]
  exact add_le_add hd le_rfl

end Critical.Shield.Alarm.OffBall.Source
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segCrossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}

local notation "μ₀" => (law P : Measure (Space Ω))
open OffBall.Source


theorem segment_post_pair_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
      a.Origin W (segment φ χ t₀ ht₀) L B → ∀ j < a.r.k, priorSafe a P (j+1) →
      let X := a.r.logPoint (j+1)
      loadAt μ₀ (courseField a (j+1) X) 2 X ≤
        loadAt μ₀ (courseField a j X) 2 X + N⁻¹ := by
  filter_upwards [segment_outgoing_charge W φ χ m L B hm] with N hn
  intro t₀ ht₀ a ha ho j hj hp X
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i (hi.trans (Nat.lt_succ_self _))).safe⟩
  have he : X = OffBall.Source.decision b := by
    unfold X
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  rw [he]
  exact hn ht₀ (v := b) ho ha (hp j (Nat.lt_succ_self _)).safe

namespace MeanPath

theorem segment_post_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
      a.Origin W (segment φ χ t₀ ht₀) L B → ∀ j < a.r.k, priorSafe a P (j+1) →
      let X := a.r.logPoint (j+1)
      total a P (j+1) X ≤
        total a P j X + N⁻¹ := by
  filter_upwards [segment_outgoing_charge_one W φ χ m L B hm] with N hn
  intro t₀ ht₀ a ha ho j hj hp X
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i (hi.trans (Nat.lt_succ_self _))).safe⟩
  have he : X = OffBall.Source.decision b := by
    unfold X
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  rw [he]
  exact hn ht₀ (v := b) ho ha (hp j (Nat.lt_succ_self _)).safe

end MeanPath

end Critical.Shield.Method
