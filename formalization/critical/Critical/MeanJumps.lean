import Critical.MeanTrack
import Critical.MeanSpread

/-! Each insertion on the actual prefix is negligible at every
subsequent observation radius, uniformly in the chosen stopping time. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance meanJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 280000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean



variable (r : Track v)

theorem mean_valid (h : v.p.Origin W φ L B) (hmv : MovingProbes m) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Mean.Valid μ₀ (r.field j x) x := by
  have hh := r.mean_regular h hmv hj hx
  obtain ⟨C,hC,hb⟩ := r.bounded h hj
  exact ⟨⟨fun _ => hh.input.measurable,C,hC,fun _ z => (hb x hx z).1⟩,
    Mean.even hh.field hh.real hh.input.symm,hh.field⟩

def MeanJumps (r : Track v) (y E : ℝ) : Prop :=
  ∀ j < r.k, let x := r.logRadius (j+1)
    Mean.price μ₀ (r.field (j+1) x) y ≤ Mean.price μ₀ (r.field j x) y + E

theorem jump_costs {D K A κ γ : ℝ} (hK : 0 ≤ K) (hk : 0 < κ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W φ L B → v.p.i.length = l → ∀ y, r.logRadius r.k ≤ y →
      r.SlotPrices 1 D K A κ γ y → r.MeanJumps y (Force.tiny l^1800) := by
  obtain ⟨C,hC,h⟩ := Mean.jump_transport
  filter_upwards [eventually_ge_atTop (1:ℝ),tiny_margins C,
    Mean.read_small (add_nonneg hK hK) (Force.replaceCost_nonneg 1 zero_le_one zero_le_one)
      hk (by decide : 1801+5 ≤ 3072) le_rfl] with l hl hc hh
  intro s v r ho he y hy hs j hj x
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

theorem mean_jumps (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hmv : MovingProbes m) {f : ℝ} (hf : 0 < f) (ht : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W φ L B → v.p.i.length = l → ∀ y, r.logRadius r.k ≤ y → r.Peel f z₁ K c y →
      r.MeanJumps y (Force.tiny l^1800) := by
  obtain ⟨K,hK,hs⟩ := Peel.estimates W φ m L B hf hu hc
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,h⟩ :=
    slot_prices W φ m L B hm ht (half_pos hc) (by decide : 0 < 1) (by decide)
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,h,jump_costs (D := D) (A := A) (γ := γ) hC hκ W φ m L B hmv] with l he hh hv
  intro s v r ho hl y hy hp
  exact hv r ho hl y hy (hh r ho hl y (he r ho hl y hp))

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
