import Critical.PairPrefixVelocities

/-! Integrated rates at the running cut. The previous prefix is read
on complete intervals, while the last interval can end mid-arc. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance pairPrefixPricesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

variable {r : Track v}

theorem track_costs {D K A κ γ : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hk : 0 < κ) (hg : 0 < γ) (m : Method q.setup) (P : ProbabilityMeasure Ω) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.i.length = l → ∀ y, r.logRadius r.k ≤ y → r.SlotPrices 2 D K A κ γ y →
      r.Advance (Force.tiny l^760) (Force.tiny l^1800) y := by
  have hn : (2:ℕ) ≤ 4 := by decide
  have ht : 0 < (2:ℕ) := by decide
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Force.Spread.weighted hA (mul_nonneg (cumulantWeightSum_nonneg (Fin 2)) hD)
      hg le_rfl hn (by decide : 760+5 ≤ 255*(2+1)) (by decide),
    Force.Spread.weighted (add_nonneg hK hK)
      (Force.replaceCost_nonneg 2 zero_le_one zero_le_one) hk le_rfl hn
      (by decide : 1800+5 ≤ 3072) le_rfl] with l hl h₁ h₂
  intro s v r he y hy h
  subst l
  have hh := Force.tiny_pos v.p.i.length_pos
  refine ⟨pow_nonneg hh.le _,?_,?_⟩
  · intro j hj x hx hxy i
    obtain ⟨hs,hd⟩ := h.slots j hj x hx hxy
    exact h₁ (h.flux j hj x hx i) (hs.main hd ht i)
  · intro j hj
    have hu : r.logRadius (j+1) ≤ y := le_trans
      (Real.log_le_log (Real.sqrt_pos.mpr (v.p.r.pos _)) (Real.sqrt_le_sqrt
        (v.p.r.increasing hj (r.prior.trans v.inside.le)))) hy
    have hf := h.kernel _ hj.le _ (r.incoming hj)
    have hg' := h.kernel _ hj _ (r.outgoing hj)
    have hs := (h.slots _ hj.le _ (r.incoming hj) hu).1
    have hu' := (h.slots _ hj _ (r.outgoing hj) hu).1
    have hv := h₂ (hg'.diff hf) (hs.jump hu' ht hl (h.changes j hj))
    rw [Force.scaling,show (2*2-4:ℕ) = 0 by decide,pow_zero,mul_one] at hv
    exact hv

theorem advance_costs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    {f : ℝ} (hf : 0 < f) (ht : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W φ L B → v.p.i.length = l → ∀ y, r.logRadius r.k ≤ y → r.Peel f z₁ K c y →
      r.Advance (Force.tiny l^760) (Force.tiny l^1800) y := by
  obtain ⟨K,hK,hs⟩ := Peel.estimates W φ m L B hf hu hc
  obtain ⟨D,C,A,κ,γ,hD,hC,hA,hκ,hγ,h⟩ :=
    slot_prices W φ m L B hm ht (half_pos hc) (by decide : 0 < 2) (by decide)
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,h,track_costs hC hD hA hκ hγ m P] with l he hh hv
  intro s v r ho hl y hy hp
  exact hv r hl y hy (hh r ho hl y (he r ho hl y hp))

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
