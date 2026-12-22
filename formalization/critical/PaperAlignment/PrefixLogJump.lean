import PaperAlignment.PrefixLogBudget
import Critical.MeanOutgoing

/-! The diagonal projection of the two differences at a change costs
at most a fixed multiple of the corresponding unprojected difference. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance logDifferenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan Boot Force

open Force.Mean

theorem projected_step (k : ℕ) :
    ∀ᶠ N in atTop, ∀ {x : ℝ} (p : ℤ)
      {F G : (Fin k → UnitTorus) → ℂ}, Integrable F → Integrable G →
      scaledCumulantNorm p (Real.exp x) (fun z => G z - F z) ≤ tiny N^1537 →
      scaledCumulantNorm p (Real.exp x) (removeCumulantDiagonal (radiusTime x/16) G) ≤
        scaledCumulantNorm p (Real.exp x) (removeCumulantDiagonal (radiusTime x/16) F) +
        tiny N^1536 := by
  obtain ⟨C,hC,h⟩ := scaledCumulantNorm_removeDiagonal_le (n:=k) (L:=1)
    (show (0:ℝ) < 1/16 by norm_num)
  filter_upwards [tiny_margins C,eventually_gt_atTop (0:ℝ)] with N hc hn
  intro x p F G hf hg hsmall
  refine (scaledCumulantNorm_projected_le_add_jump (Real.exp_pos _) (peeling x) p hf hg).trans
    (add_le_add le_rfl ?_)
  rw [show radiusTime x/16 = 1/16*(Real.exp x)^2 by unfold radiusTime; ring]
  refine (h (Real.exp_pos x) p _ (hg.sub hf)).trans
    ((mul_le_mul_of_nonneg_left hsmall hC).trans ?_)
  have ht := tiny_pos hn
  rw [show 1537 = 1536+1 from rfl,pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (hc.trans (by norm_num))

private theorem log_lower_one {F : Ends (Fin 1) → ℂ} {C K η : ℝ} (h : Spread γ (Real.exp x) C F)
    (hC : 0 ≤ C) (hK : C ≤ K) (hη : η ≤ γ) : Spread η (Real.exp x) K F := by
  intro z i j
  have hk := hC.trans hK
  exact (h z i j).trans (mul_le_mul
    (div_le_div_of_nonneg_right hK (by positivity))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hη
      (div_nonneg dist_nonneg (Real.exp_pos _).le)))) (Real.exp_pos _).le (by positivity))


theorem post_mean_log (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ n in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → v.p.i.length = n →
      v.p.safe (supply P) v.j →
      let X := decision v
      Mean.price (supply P) (courseField v.p (v.j+1) X) X ≤
        Mean.price (supply P) (courseField v.p v.j X) X + tiny n^1536 := by
  obtain ⟨C,hC,hslot⟩ := incoming_slots q
  obtain ⟨K,γ,hK,hγ,hout⟩ := outgoing_one W φ m L B hm
  obtain ⟨A,κ,hA,hκ,hin⟩ := scan_one W φ m L B hm
  have hb : 0 ≤ max K A := le_max_of_le_left hK
  filter_upwards [hslot,hout,hin,completed_slots q,eventually_ge_atTop (1:ℝ),
    projected_step 1,Mean.read_small (add_nonneg hb hb)
      (replaceCost_nonneg 1 (zero_le_one.trans hC) zero_le_one) (lt_min hγ hκ)
      (by decide : 1537+5 ≤ 3072) le_rfl] with n h₁ h₂ h₃ h₄ hn hj h₅
  intro s v ho he hs X
  obtain ⟨hS,hπ⟩ := h₁ (v := v) ho he
  obtain ⟨⟨p⟩,hp⟩ := h₂ ho he v.j v.inside (decision_time v)
  have hc := jump_charge_one hn hC ho p hS (h₄ (v := v) ho he hs hπ p)
  have hi := h₃ ho he (full v) v.j le_rfl _ (at_decision v)
  have hw := (log_lower_one hp hK (le_max_left K A) (min_le_left γ κ)).diff
    (log_lower_one hi hA (le_max_right K A) (min_le_right γ κ))

  have hl := one_limited ((full v).limited ho (le_refl v.j) (at_decision v))
  have hr := one_limited (p.limited ho v.inside)
  have hd := h₅ ((hr.cont (supply P) (peeling X)).sub (hl.cont (supply P) (peeling X))) hw hc
  rw [track_field (full v) ho (le_refl v.j) (at_decision v)]
  exact hj (x:=X) 2 (Mean.first_int (supply P) X hl) (Mean.first_int (supply P) X hr) hd

theorem post_pair_log (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ n in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → v.p.i.length = n →
      v.p.safe (supply P) v.j →
      let X := decision v
      Mean.pairCost (supply P) (courseField v.p (v.j+1) X) X ≤
        Mean.pairCost (supply P) (courseField v.p v.j X) X + tiny n^1536 := by
  obtain ⟨C,hC,hslot⟩ := incoming_slots q
  obtain ⟨K,γ,hK,hγ,hout⟩ := outgoing_spread W φ m L B hm
  obtain ⟨A,κ,hA,hκ,hin⟩ := scan_spread W φ m L B hm
  have hb : 0 ≤ max K A := le_max_of_le_left hK
  filter_upwards [hslot,hout,hin,completed_slots q,eventually_ge_atTop (1:ℝ),
    projected_step 3,Mean.weighted_eventually (add_nonneg hb hb)
      (replaceCost_nonneg 2 (zero_le_one.trans hC) zero_le_one) (lt_min hγ hκ)
      (le_refl 2) (by decide) (by decide : 1537+2 ≤ 3072) le_rfl] with n h₁ h₂ h₃ h₄ hn hj h₅
  intro s v ho he hs X
  obtain ⟨hS,hπ⟩ := h₁ (v := v) ho he
  obtain ⟨⟨p⟩,hp⟩ := h₂ ho he v.j v.inside (decision_time v)
  have hc := jump_charge hn hC ho p hS (h₄ (v := v) ho he hs hπ p)
  have hi := h₃ ho he (full v) v.j le_rfl _ (at_decision v)
  have hw := (lower_rate hp hK (le_max_left K A) (min_le_left γ κ)).diff
    (lower_rate hi hA (le_max_right K A) (min_le_right γ κ))

  have hd := h₅ hw hc coarseCovarianceOrder
  have hl := (full v).limited ho (le_refl v.j) (at_decision v)
  have hr := p.limited ho v.inside
  have hi {V : Space Ω → UnitTorusOperator} (h : Limited (fun _ : Fin 2 => V)) :
      Integrable (Mean.second (supply P) V X) :=
    ((h.cont (supply P) (peeling X)).comp (Segment.site_cont coarseCovarianceOrder)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [track_field (full v) ho (le_refl v.j) (at_decision v)]
  exact hj (x:=X) 0 (hi hl) (hi hr) hd

end Critical.Shield.Alarm.OffBall.Source
