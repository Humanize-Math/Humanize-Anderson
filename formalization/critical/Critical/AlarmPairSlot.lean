import Critical.AlarmPairGap
import Critical.AlarmScaleTransfer

/-! No covariance-remainder input is needed. A localized two-slot
estimate and the actual jump mechanism suffice on all time intervals. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance pairSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 810000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {K e z₁ c : ℝ} {r : v.Retained} {j : ℕ} {x y : ℝ}

local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N₀" => v.p.i.length
local notation "R" => r.logRadius

theorem two_slots {D K A κ γ : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hk : 0 < κ) (hg : 0 < γ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → v.p.i.length = l → r.SlotPrices 2 D K A κ γ →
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
  intro s v r ho he h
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

theorem Windows.remaining (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hc : 0 < c) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → v.p.i.length = l → r.Windows z₁ c → r.Remainder := by
  obtain ⟨D,K,A,κ,γ,hD,hK,hA,hκ,hγ,h⟩ :=
    slot_prices W φ m L B hm hz₁ hc (by decide : 0 < 2) (by decide)
  obtain ⟨b,hb,hb'⟩ := two_slots hK hD hA hκ hγ W φ m L B hmv
  filter_upwards [h,hb',Stored.remaining W φ m L B hb] with l hl hp hu
  intro s v r ho he hv
  obtain ⟨h₁,h₂⟩ := hp r ho he (hl r ho he hv)
  exact hu r ho he h₁ h₂

theorem Peel.hierarchy (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hmv : MovingProbes m) {f H : ℝ}
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → v.p.i.length = l → r.Peel f z₁ K c →
      r.SeedHeight 3 H → r.SeedHeight 4 H → r.Lower → r.Bare := by
  obtain ⟨K,hK,hs⟩ := Peel.estimates W φ m L B hf hu hc
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,upper_eventually W φ m L B hm hz₁ (half_pos hc) hH (le_refl 3) (by decide),
    upper_eventually W φ m L B hm hz₁ (half_pos hc) hH (by decide) (le_refl 4),
    Windows.remaining W φ m L B hm hmv hz₁ (half_pos hc)] with l he h₃ h₄ hr
  intro s v r ho hl h a b d
  have hv := he r ho hl h
  exact bare_of_upper d (hr r ho hl hv) (h₃ r ho hl hv a) (h₄ r ho hl hv b)

end Critical.Shield.Alarm.Visit.Retained
