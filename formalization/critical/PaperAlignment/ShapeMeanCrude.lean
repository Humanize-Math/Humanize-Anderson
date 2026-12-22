import Critical.MeanCrude
import Critical.MeanJumps
import PaperAlignment.ShapePairSlots

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open TwoLoop.Return.FinitePart
open scoped FixedMass InnerProductSpace Topology
local instance segCrudeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1100000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean


open scoped ENNReal


theorem segment_price_from_slots {D K A κ γ : ℝ} (hK : 0 ≤ K) (hk : 0 < κ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m) :
    ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W (segment φ χ t₀ ht₀) L B → v.p.i.length = l → ∀ y ∈ Icc (r.logRadius r.k) (r.logRadius (r.k+1)),
        r.SlotPrices 1 D K A κ γ y → Mean.price (supply P) (r.field r.k y) y ≤ tiny l^249 := by
  obtain ⟨U,hU,hu⟩ := Mean.clear
  filter_upwards [tiny_margins U,
    Mean.read_small hK zero_le_one hk (by decide : 250+5 ≤ 255) (by decide)] with l hc hs
  intro t₀ ht₀ s v r ho hl y hy hw
  subst l
  have hv := r.mean_valid ho hmv le_rfl hy
  have hh := hs (hv.measured.cont (supply P) (peeling y)) (hw.kernel _ le_rfl _ hy)
    (one_height v.p.i.length_pos (hw.slots _ le_rfl _ hy le_rfl).1)
  have he := hu y _ (Mean.first_cont (supply P) y hv.measured)
  refine he.trans ((mul_le_mul_of_nonneg_left hh hU).trans ?_)
  rw [show 250 = 249+1 from rfl,pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg (tiny_pos v.p.i.length_pos).le _) (hc.trans (by norm_num))

theorem segment_mean_crude (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hmv : MovingProbes m) {f : ℝ} (hf : 0 < f) (ht : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W (segment φ χ t₀ ht₀) L B → v.p.i.length = l →
      ∀ y ∈ Icc (r.logRadius r.k) (r.logRadius (r.k+1)), r.Peel f z₁ K c y →
        Mean.price (supply P) (r.field r.k y) y ≤ tiny l^249 := by
  obtain ⟨K,hK,hs⟩ := Peel.segment_estimates W φ χ m L B hf hu hc
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,h⟩ :=
    segment_slot_prices W φ χ m L B hm ht (half_pos hc) (by decide : 0 < 1) (by decide)
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,h,segment_price_from_slots (D := D) (A := A) (γ := γ) hC hκ W φ χ m L B hmv]
    with l he hh hv
  intro t₀ ht₀ s v r ho hl y hy hp
  exact hv ht₀ r ho hl y hy (hh ht₀ r ho hl y (he ht₀ r ho hl y hp))

theorem segment_jump_costs {D K A κ γ : ℝ} (hK : 0 ≤ K) (hk : 0 < κ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m) :
    ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W (segment φ χ t₀ ht₀) L B → v.p.i.length = l → ∀ y, r.logRadius r.k ≤ y →
      r.SlotPrices 1 D K A κ γ y → r.MeanJumps y (Force.tiny l^1800) := by
  obtain ⟨C,hC,h⟩ := Mean.jump_transport
  filter_upwards [eventually_ge_atTop (1:ℝ),tiny_margins C,
    Mean.read_small (add_nonneg hK hK) (Force.replaceCost_nonneg 1 zero_le_one zero_le_one)
      hk (by decide : 1801+5 ≤ 3072) le_rfl] with l hl hc hh
  intro t₀ ht₀ s v r ho he y hy hs j hj x
  subst l
  have hu : x ≤ y := le_trans
    (Real.log_le_log (Real.sqrt_pos.mpr (v.p.r.pos _)) (Real.sqrt_le_sqrt
      (v.p.r.increasing hj (r.prior.trans v.inside.le)))) hy
  have hu₀ := r.mean_valid ho hmv hj.le (r.incoming hj)
  have hu₁ := r.mean_valid ho hmv hj (r.outgoing hj)
  have hf := hs.kernel _ hj.le _ (r.incoming hj)
  have hg := hs.kernel _ hj _ (r.outgoing hj)
  have hw := (hs.slots _ hj.le _ (r.incoming hj) hu).1
  have hw' := (hs.slots _ hj _ (r.outgoing hj) hu).1
  have hi := hh ((hu₁.measured.cont (supply P) (peeling x)).sub
    (hu₀.measured.cont (supply P) (peeling x))) (hg.diff hf)
      (hw.jump hw' (by decide) hl (hs.changes j hj))
  refine (h hu hu₀ hu₁).trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hi hC).trans ?_))
  have ht := tiny_pos v.p.i.length_pos
  rw [show 1801 = 1800 + 1 from rfl,pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (hc.trans (by norm_num))

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
