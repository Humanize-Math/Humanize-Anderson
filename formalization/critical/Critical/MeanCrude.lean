import Critical.MeanSeedTrack

/-! A uniform small bound on the projected mean before using its
equation. This only uses the one-slot tail estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance meanCrudeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 280000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean


open scoped ENNReal

theorem one_height {V : Space Ω → UnitTorusOperator} {l : ℝ} (hl : 0 < l)
    (h : SlotBound (supply P) V x 1 (slotSize l)) :
    Height x (1*tiny l^255) (tensor (I := Fin 1) (supply P) V x) := by
  intro z
  let u := (z (0,false),z (0,true))
  have hh := h.bound u
  rw [Nat.cast_one] at hh
  have hi : MemLp (windowSlot V x u) 1 (supply P) :=
    ⟨(h.meas u).aestronglyMeasurable,lt_of_le_of_lt hh ENNReal.ofReal_lt_top⟩
  rw [tensor,physicalHeatCumulant,uvOrderedCumulant_fin_one,one_mul,Nat.mul_one]
  refine (norm_integral_le_integral_norm (windowSlot V x u)).trans ?_
  have hp := tiny_pos hl
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ tiny l ^ 255/(Real.exp x)^6),
    ofReal_integral_norm_eq_lintegral_enorm (hi.integrable le_rfl),
    ← eLpNorm_one_eq_lintegral_enorm]
  exact hh

theorem price_from_slots {D K A κ γ : ℝ} (hK : 0 ≤ K) (hk : 0 < κ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W φ L B → v.p.i.length = l → ∀ y ∈ Icc (r.logRadius r.k) (r.logRadius (r.k+1)),
        r.SlotPrices 1 D K A κ γ y → Mean.price (supply P) (r.field r.k y) y ≤ tiny l^249 := by
  obtain ⟨U,hU,hu⟩ := Mean.clear
  filter_upwards [tiny_margins U,
    Mean.read_small hK zero_le_one hk (by decide : 250+5 ≤ 255) (by decide)] with l hc hs
  intro s v r ho hl y hy hw
  subst l
  have hv := r.mean_valid ho hmv le_rfl hy
  have hh := hs (hv.measured.cont (supply P) (peeling y)) (hw.kernel _ le_rfl _ hy)
    (one_height v.p.i.length_pos (hw.slots _ le_rfl _ hy le_rfl).1)
  have he := hu y _ (Mean.first_cont (supply P) y hv.measured)
  refine he.trans ((mul_le_mul_of_nonneg_left hh hU).trans ?_)
  rw [show 250 = 249+1 from rfl,pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg (tiny_pos v.p.i.length_pos).le _) (hc.trans (by norm_num))

theorem mean_crude (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hmv : MovingProbes m) {f : ℝ} (hf : 0 < f) (ht : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W φ L B → v.p.i.length = l →
      ∀ y ∈ Icc (r.logRadius r.k) (r.logRadius (r.k+1)), r.Peel f z₁ K c y →
        Mean.price (supply P) (r.field r.k y) y ≤ tiny l^249 := by
  obtain ⟨K,hK,hs⟩ := Peel.estimates W φ m L B hf hu hc
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,h⟩ :=
    slot_prices W φ m L B hm ht (half_pos hc) (by decide : 0 < 1) (by decide)
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,h,price_from_slots (D := D) (A := A) (γ := γ) hC hκ W φ m L B hmv]
    with l he hh hv
  intro s v r ho hl y hy hp
  exact hv r ho hl y hy (hh r ho hl y (he r ho hl y hp))

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
