import Critical.AlarmScaleArcCost
import Critical.AlarmScaleLower

/-! High-order budgets along the screened path from the starting
kernel and pointwise tails on a logarithmic neighborhood. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance scaleTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 820000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {z₁ c f H D K A κ γ : ℝ} {n : ℕ} {r : v.Retained}

local notation "μ" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

def SeedHeight (r : v.Retained) (n : ℕ) (H : ℝ) : Prop :=
  Force.Height (r.logRadius 0) (H*Force.tiny N^(255*(n+1)))
    (Force.tensor (I := Fin n) μ (r.field 0 (r.logRadius 0)) (r.logRadius 0))

def Upper (r : v.Retained) (n : ℕ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.cost 0 x (Force.tensor (I := Fin n) μ (r.field j x) x) ≤
      Force.budget N * Force.small N^(4*n+3)

theorem SlotPrices.sources (h : r.SlotPrices n D K A κ γ)
    (hs : r.SeedHeight n H) (p : Force.Prices n N H D K A κ γ) (hn : 3 ≤ n) :
    r.Sources n (Force.principalPrice N n) (Force.principalPrice N n) (Force.jumpPrice N n) := by
  have ht := Force.tiny_pos v.p.i.length_pos
  refine ⟨pow_nonneg ht.le _,pow_nonneg ht.le _,pow_nonneg ht.le _,hn,?_,?_,?_⟩
  · have hx : r.logRadius 0 ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) :=
      ⟨le_rfl,r.ordered 0 (Nat.zero_le _)⟩
    exact p.start (h.kernel 0 (Nat.zero_le _) _ hx) hs
  · intro j hj x hx
    exact p.active (h.slots j hj x hx).1 (h.slots j hj x hx).2 (h.flux j hj x hx)
  · intro j hj
    exact p.insert (h.kernel _ hj.le _ (r.incoming hj)) (h.kernel _ hj _ (r.outgoing hj))
      (h.slots _ hj.le _ (r.incoming hj)).1 (h.slots _ hj _ (r.outgoing hj)).1 (h.changes j hj)

theorem upper_eventually (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hz₁ : 0 < z₁) (hc : 0 < c) (hH : 0 ≤ H) (hn : 3 ≤ n) (hu : n ≤ 4) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → v.p.i.length = l → r.Windows z₁ c →
        r.SeedHeight n H → r.Upper n := by
  obtain ⟨D,K,A,κ,γ,hD,hK,hA,hκ,hγ,h⟩ := slot_prices W φ m L B hm hz₁ hc (by omega) hu
  filter_upwards [h,Force.prices hK hH hA hD hκ hγ hn hu,Force.tiny_margins (5+q.setup.loss.K)]
    with l hl hp ht
  intro s v r ho he hv hs j hj x hx
  subst l
  have hk : (r.k:ℝ) ≤ q.setup.loss.K*v.p.i.length :=
    (Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
      (v.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  exact (((hl r ho rfl hv).sources hs hp hn).charge ho hj hx).trans
    (Force.quota_pay v.p.i.length_pos hu ht hk)

theorem bare_of_upper (h : r.Lower) (he : r.Remainder) (h₃ : r.Upper 3) (h₄ : r.Upper 4) :
    r.Bare := by
  intro j hj x hx
  exact ⟨h.first j hj x hx,h.second j hj x hx,he j hj x hx,h₃ j hj x hx,h₄ j hj x hx⟩

theorem Peel.bare (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → v.p.i.length = l → r.Peel f z₁ K c →
      r.SeedHeight 3 H → r.SeedHeight 4 H → r.Lower → r.Remainder → r.Bare := by
  obtain ⟨K,hK,hs⟩ := Peel.estimates W φ m L B hf hu hc
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,upper_eventually W φ m L B hm hz₁ (half_pos hc) hH (le_refl 3) (by decide),
    upper_eventually W φ m L B hm hz₁ (half_pos hc) hH (by decide) (le_refl 4)] with l he h₃ h₄
  intro s v r ho hl h a b d e
  have hv := he r ho hl h
  exact bare_of_upper d e (h₃ r ho hl hv a) (h₄ r ho hl hv b)

end Critical.Shield.Alarm.Visit.Retained
