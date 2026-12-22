import PaperAlignment.ShapeAlarmPeel
import PaperAlignment.ShapeCellSeed

/-! Simultaneous estimates for the first four levels before a retained visit. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmPairGapN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 810000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {K e z₁ c : ℝ} {r : v.Retained} {j : ℕ} {x y : ℝ}

local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N₀" => v.p.i.length
local notation "R" => r.logRadius

open Force.PairHeat

theorem Stored.segment_remaining (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → v.p.i.length = l → r.Stored γ →
      r.Glide (Force.tiny l^760) (Force.tiny l^1800) → r.Remainder := by
  obtain ⟨C,hC,hc⟩ := decay hg
  filter_upwards [window_price q.setup.loss.pos.le hC,eventually_ge_atTop (1:ℝ)] with l hp hl
  intro t₀ ht₀ s v r ho he hs h j hj y hy
  subst l
  let a := r.logRadius 0
  let N := v.p.i.length
  have ha := (r.before hj).trans hy.1
  let t := windowStart N a y
  have ht : t ∈ Icc a y := (time_lookback hl ha).1
  have hcount : (j:ℝ) ≤ q.setup.loss.K*N :=
    (Nat.cast_le.mpr ((hj.trans r.prior).trans v.inside.le)).trans
      (v.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  rw [Force.pair_cost_zero]
  let S := ∫ z, ‖cleared (law P : Measure (Space Ω)) (r.field j y) y z‖
  have hS : S ≤ Force.tiny N^508 := ordinary (hs j hj y hy) hg (Real.exp_pos _)
  apply hp ha hcount hS
  obtain ⟨i,hi,hu,hcost⟩ := h.cross ho hj hy ht
  have hf := r.inputs ho hj hy
  have hu' := r.inputs ho (hi.trans hj) hu
  have hw : Real.exp y ≤ 1 := by
    have hh := (OffBall.Source.interval m r hj hy).2.trans
      (v.p.r.unit _ ((hj.trans r.prior).trans_lt v.inside))
    exact le_of_sq_le_sq (by rw [one_pow]; exact hh) zero_le_one
  exact (advance (law P : Measure (Space Ω)) hf hu' ht.2).trans (add_le_add
    (hc hu' ht.2 hw (hs i (hi.trans hj) t hu))
    (mul_le_mul_of_nonneg_left hcost (by norm_num)))

end Critical.Shield.Alarm.Visit.Retained
end

noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmScaleTransferN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 820000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {z₁ c f H D K A κ γ : ℝ} {n : ℕ} {r : v.Retained}


theorem segment_upper_eventually (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hz₁ : 0 < z₁) (hc : 0 < c) (hH : 0 ≤ H) (hn : 3 ≤ n) (hu : n ≤ 4) :
    ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → v.p.i.length = l → r.Windows z₁ c →
        r.SeedHeight n H → r.Upper n := by
  obtain ⟨D,K,A,κ,γ,hD,hK,hA,hκ,hγ,h⟩ := segment_slot_prices W φ ψ m L B hm hz₁ hc (by omega) hu
  filter_upwards [h,Force.prices hK hH hA hD hκ hγ hn hu,Force.tiny_margins (5+q.setup.loss.K)]
    with l hl hp ht
  intro t₀ ht₀ s v r ho he hv hs j hj x hx
  subst l
  have hk : (r.k:ℝ) ≤ q.setup.loss.K*v.p.i.length :=
    (Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
      (v.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  exact (((hl ht₀ r ho rfl hv).sources hs hp hn).charge ho hj hx).trans
    (Force.quota_pay v.p.i.length_pos hu ht hk)

end Critical.Shield.Alarm.Visit.Retained
end

noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmPairSlotN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 810000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {K e z₁ c : ℝ} {r : v.Retained} {j : ℕ} {x y : ℝ}

local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N₀" => v.p.i.length
local notation "R" => r.logRadius

theorem segment_two_slots {D K A κ γ : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hk : 0 < κ) (hg : 0 < γ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → v.p.i.length = l → r.SlotPrices 2 D K A κ γ →
      r.Stored b ∧ r.Glide (Force.tiny l^760) (Force.tiny l^1800) := by
  obtain ⟨b,hb,hp⟩ := Force.PairHeat.moment hK hk
  refine ⟨b,hb,?_⟩
  have hn : (2:ℕ) ≤ 4 := by decide
  have ht : 0 < (2:ℕ) := by decide
  filter_upwards [hp,eventually_ge_atTop (1:ℝ),
    Force.Spread.weighted hA (mul_nonneg (cumulantWeightSum_nonneg (Fin 2)) hD)
      hg le_rfl hn (by decide : 760+5 ≤ 255*(2+1)) (by decide),
    Force.Spread.weighted (add_nonneg hK hK)
      (Force.replaceCost_nonneg 2 zero_le_one zero_le_one) hk le_rfl hn
      (by decide : 1800+5 ≤ 3072) le_rfl] with l hprice hl h₁ h₂
  intro t₀ ht₀ s v r ho he h
  subst l
  have hh := Force.tiny_pos v.p.i.length_pos
  refine ⟨?_,pow_nonneg hh.le _,?_,?_⟩
  · intro j hj x hx
    have hu := (OffBall.Source.interval m r hj hx).2.trans
      (v.p.r.unit _ ((hj.trans r.prior).trans_lt v.inside))
    have hw : Real.exp x ≤ 1 := le_of_sq_le_sq (by rw [one_pow]; exact hu) zero_le_one
    exact hprice (r.inputs ho hj hx) (r.stationary ho hmv hj hx) hw
      (h.slots j hj x hx).1 (h.kernel j hj x hx)
  · intro j hj x hx i
    obtain ⟨hs,hd⟩ := h.slots j hj x hx
    exact h₁ (h.flux j hj x hx i) (hs.main hd ht i)
  · intro j hj
    have hf := h.kernel _ hj.le _ (r.incoming hj)
    have hg' := h.kernel _ hj _ (r.outgoing hj)
    have hs := (h.slots _ hj.le _ (r.incoming hj)).1
    have hu := (h.slots _ hj _ (r.outgoing hj)).1
    have hv := h₂ (hg'.diff hf) (hs.jump hu ht hl (h.changes j hj))
    rw [Force.scaling,show (2*2-4:ℕ) = 0 by decide,pow_zero,mul_one] at hv
    exact hv

theorem Windows.segment_remaining (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hc : 0 < c) :
    ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → v.p.i.length = l → r.Windows z₁ c → r.Remainder := by
  obtain ⟨D,K,A,κ,γ,hD,hK,hA,hκ,hγ,h⟩ :=
    segment_slot_prices W φ ψ m L B hm hz₁ hc (by decide : 0 < 2) (by decide)
  obtain ⟨b,hb,hb'⟩ := segment_two_slots hK hD hA hκ hγ W φ ψ m L B hmv
  filter_upwards [h,hb',Stored.segment_remaining W φ ψ m L B hb] with l hl hp hu
  intro t₀ ht₀ s v r ho he hv
  obtain ⟨h₁,h₂⟩ := hp ht₀ r ho he (hl ht₀ r ho he hv)
  exact hu ht₀ r ho he h₁ h₂

theorem Peel.segment_hierarchy (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hmv : MovingProbes m) {f H : ℝ}
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → v.p.i.length = l → r.Peel f z₁ K c →
      r.SeedHeight 3 H → r.SeedHeight 4 H → r.Lower → r.Bare := by
  obtain ⟨K,hK,hs⟩ := Peel.segment_estimates W φ ψ m L B hf hu hc
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,segment_upper_eventually W φ ψ m L B hm hz₁ (half_pos hc) hH (le_refl 3) (by decide),
    segment_upper_eventually W φ ψ m L B hm hz₁ (half_pos hc) hH (by decide) (le_refl 4),
    Windows.segment_remaining W φ ψ m L B hm hmv hz₁ (half_pos hc)] with l he h₃ h₄ hr
  intro t₀ ht₀ s v r ho hl h a b d
  have hv := he ht₀ r ho hl h
  exact bare_of_upper d (hr ht₀ r ho hl hv) (h₃ ht₀ r ho hl hv a) (h₄ ht₀ r ho hl hv b)

end Critical.Shield.Alarm.Visit.Retained
end

noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmPairTwoN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 810000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {K e z₁ c : ℝ} {r : v.Retained} {j : ℕ} {x y : ℝ}

local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N₀" => v.p.i.length
local notation "R" => r.logRadius

theorem Windows.segment_lower (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hz₁ : 0 < z₁) (hc : 0 < c) :
    ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → v.p.i.length = l → r.Windows z₁ c → r.FirstPrice → r.Lower := by
  obtain ⟨D,K,A,κ,γ,_,hK,_,hκ,_,h⟩ :=
    segment_slot_prices W φ ψ m L B hm hz₁ hc (by decide : 0 < 2) (by decide)
  filter_upwards [h,Force.tiny_margins 2,
    Force.Spread.weighted hK (cumulantWeightSum_nonneg (Fin 2)) hκ le_rfl (by decide)
      (by decide : 497+5 ≤ 510) (by decide)] with l hl hp hu
  intro t₀ ht₀ s v r ho he hv hf
  subst l
  have hh := hl ht₀ r ho rfl hv
  refine ⟨hf,?_⟩
  intro j hj x hx
  have ht := Force.tiny_pos v.p.i.length_pos
  have h₀ := (hh.slots j hj x hx).1
  have h₁ := h₀.production h₀ 0
  have he : Force.vary (r.field j x) (r.field j x) (0 : Fin 2) = fun _ => r.field j x := by
    funext i
    simp [Force.vary]
  rw [he,show (2-1:ℕ) = 1 from rfl,pow_one] at h₁
  have h₂ : Force.Height (n := 2) x (cumulantWeightSum (Fin 2)*Force.tiny v.p.i.length^510)
      (Force.tensor (law P : Measure (Space Ω)) (r.field j x) x) := by
    rw [show (510:ℕ) = 255+255 from rfl,pow_add]
    exact h₁
  have hh' := hu (hh.kernel j hj x hx) h₂
  rw [Force.scaling,show (2*2-4:ℕ) = 0 by decide,pow_zero,mul_one] at hh'
  rw [Force.pair_cost_zero,← mul_div_assoc,Force.PairHeat.powers v.p.i.length_pos]
  refine hh'.trans ?_
  change Force.tiny v.p.i.length^497 ≤ Force.tiny v.p.i.length^496/2/2
  rw [pow_succ _ 496]
  linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le 496)]

theorem Peel.segment_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hmv : MovingProbes m) {f H : ℝ}
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → v.p.i.length = l → r.Peel f z₁ K c →
      r.SeedHeight 3 H → r.SeedHeight 4 H → r.FirstPrice → r.Bare := by
  obtain ⟨K,hK,hs⟩ := Peel.segment_estimates W φ ψ m L B hf hu hc
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,segment_upper_eventually W φ ψ m L B hm hz₁ (half_pos hc) hH (le_refl 3) (by decide),
    segment_upper_eventually W φ ψ m L B hm hz₁ (half_pos hc) hH (by decide) (le_refl 4),
    Windows.segment_remaining W φ ψ m L B hm hmv hz₁ (half_pos hc),
    Windows.segment_lower W φ ψ m L B hm hz₁ (half_pos hc)] with l he h₃ h₄ hr hh
  intro t₀ ht₀ s v r ho hl h a b d
  have hv := he ht₀ r ho hl h
  exact bare_of_upper (hh ht₀ r ho hl hv d) (hr ht₀ r ho hl hv) (h₃ ht₀ r ho hl hv a) (h₄ ht₀ r ho hl hv b)

end Critical.Shield.Alarm.Visit.Retained
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmReady : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier}
  {β N K B L J κ : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm Topology TwoLoop.Return.FinitePart Set
open PointCut.Look (OnSegment)
variable {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

open OffBall.Source.Boot

theorem segment_seed_height {n : ℕ} (hn : 3 ≤ n) (hb : 0 < B)
    (hχ : OnSegment χ φ ψ)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ k, AdmissibleRecord W (χ k) q m L B J (v k).p) :
    ∀ᶠ k in atTop, ∀ r : (v k).Retained, r.SeedHeight n 1 := by
  have hα : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨C,hC,h⟩ := segment_start_bound φ ψ m J hα hb hn
  filter_upwards [hl.eventually (seed_power C hC n),
    hl.eventually (Record.coupling_rates zero_lt_one),
    hl.eventually_ge_atTop (2*(max φ.radius ψ.radius+3)),hl.eventually_ge_atTop (2*Real.pi)]
    with k hk hg h₁ h₂
  intro r z
  let i := (v k).p.i
  obtain ⟨c,hc,hm⟩ := (ha k).born
  obtain ⟨t₀,ht₀,heq⟩ := hχ k
  rw [heq] at hc
  have he : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hclear : i.ε*(2*(max φ.radius ψ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    change 2*(max φ.radius ψ.radius+3) ≤ i.length at h₁
    linarith only [he,h₁]
  have hw := (start_small hc).1
  have hπ : 2*Real.pi*Real.exp (start (v k)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*Real.pi)).trans ?_
    change 2*Real.pi ≤ i.length at h₂
    exact (le_div_iff₀ i.positive).mp (by linarith only [he,h₂])
  have ht : 2*(1/16*(Real.exp (start (v k)))^2) ≤ 1 := by
    linarith only [pow_le_one₀ (Real.exp_pos _).le (hw.trans i.small.le) (n := 2)]
  have hr : r.logRadius 0 = start (v k) := by
    rw [Visit.Retained.logRadius,if_pos (Nat.zero_le _)]
    rfl
  rw [seed_identity hc.origin,one_mul,hr]
  exact (h ht₀ W (v k) hc hclear hπ ht (hg _ (ha k).corridor).2.1 hm
    (fun j => (z (j,false),z (j,true)))).trans
      (div_le_div_of_nonneg_right (hk (ha k).corridor) (by positivity))

end Critical.Shield.Method

end
