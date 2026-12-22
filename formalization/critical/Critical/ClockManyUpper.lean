import Critical.ClockManyPowers

/-! Prefix hierarchies through order six, including all insertion times. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance manyTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 820000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {z₁ c f H D K A κ γ : ℝ} {n : ℕ} {r : v.Retained}

local notation "μ" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

theorem upper_six (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hz₁ : 0 < z₁) (hc : 0 < c) (hH : 0 ≤ H) (hn : 3 ≤ n) (hu : n ≤ 6) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → v.p.i.length = l → r.Windows z₁ c →
        r.SeedHeight n H → r.Upper n := by
  obtain ⟨D,K,A,κ,γ,hD,hK,hA,hκ,hγ,h⟩ := slot_prices_six W φ m L B hm hz₁ hc (by omega) hu
  filter_upwards [h,Force.prices_six hK hH hA hD hκ hγ hn hu,Force.tiny_margins (7+q.setup.loss.K)]
    with l hl hp ht
  intro s v r ho he hv hs j hj x hx
  subst l
  have hk : (r.k:ℝ) ≤ q.setup.loss.K*v.p.i.length :=
    (Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
      (v.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  exact (((hl r ho rfl hv).sources hs hp hn).charge ho hj hx).trans
    (Force.quota_six v.p.i.length_pos hu ht hk)

end Critical.Shield.Alarm.Visit.Retained
