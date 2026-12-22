import Critical.AlarmPairSlot

/-! The retained variance computation requires only the first order
bound and the scalar point tails, with no second order bootstrap. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance pairTwoFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 810000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {K e z₁ c : ℝ} {r : v.Retained} {j : ℕ} {x y : ℝ}

local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N₀" => v.p.i.length
local notation "R" => r.logRadius

def FirstPrice (r : v.Retained) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.cost 0 x (Force.tensor (I := Fin 1) μ₀ (r.field j x) x) ≤
      Force.budget N₀ * Force.small N₀^7

theorem Windows.lower (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hz₁ : 0 < z₁) (hc : 0 < c) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → v.p.i.length = l → r.Windows z₁ c → r.FirstPrice → r.Lower := by
  obtain ⟨D,K,A,κ,γ,_,hK,_,hκ,_,h⟩ :=
    slot_prices W φ m L B hm hz₁ hc (by decide : 0 < 2) (by decide)
  filter_upwards [h,Force.tiny_margins 2,
    Force.Spread.weighted hK (cumulantWeightSum_nonneg (Fin 2)) hκ le_rfl (by decide)
      (by decide : 497+5 ≤ 510) (by decide)] with l hl hp hu
  intro s v r ho he hv hf
  subst l
  have hh := hl r ho rfl hv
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

theorem Peel.ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hmv : MovingProbes m) {f H : ℝ}
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → v.p.i.length = l → r.Peel f z₁ K c →
      r.SeedHeight 3 H → r.SeedHeight 4 H → r.FirstPrice → r.Bare := by
  obtain ⟨K,hK,hs⟩ := Peel.estimates W φ m L B hf hu hc
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,upper_eventually W φ m L B hm hz₁ (half_pos hc) hH (le_refl 3) (by decide),
    upper_eventually W φ m L B hm hz₁ (half_pos hc) hH (by decide) (le_refl 4),
    Windows.remaining W φ m L B hm hmv hz₁ (half_pos hc),
    Windows.lower W φ m L B hm hz₁ (half_pos hc)] with l he h₃ h₄ hr hh
  intro s v r ho hl h a b d
  have hv := he r ho hl h
  exact bare_of_upper (hh r ho hl hv d) (hr r ho hl hv) (h₃ r ho hl hv a) (h₄ r ho hl hv b)

end Critical.Shield.Alarm.Visit.Retained
