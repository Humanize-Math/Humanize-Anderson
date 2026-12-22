import Critical.AlarmPairMoving
import Critical.AlarmPairHeat

/-! Any intermediate time can be used as the left endpoint of a
comparison, including a time shared by two adjacent levels. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance pairShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 810000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {K e z₁ c : ℝ} {r : v.Retained} {j : ℕ} {x y : ℝ}

local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N₀" => v.p.i.length
local notation "R" => r.logRadius

theorem before (r : v.Retained) {j : ℕ} (hj : j ≤ r.k) :
    r.logRadius 0 ≤ r.logRadius j := by
  induction j with
  | zero => exact le_rfl
  | succ i ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans (r.ordered i (Nat.le_of_succ_le hj))

theorem Glide.cross (h : r.Glide K e) (ho : v.p.Origin W φ L B)
    (hj : j ≤ r.k) (hy : y ∈ Icc (R j) (R (j+1))) (hx : x ∈ Icc (R 0) y) :
    ∃ i ≤ j, x ∈ Icc (R i) (R (i+1)) ∧
      Force.rangeAt μ₀ (r.field j y) (r.field i x) 2 y ≤ 2*K*(y-x)+j*e := by
  have he (k : ℕ) (hk : k ≤ r.k) (t : ℝ) (ht : t ∈ Icc (R k) (R (k+1))) :=
    Force.PairHeat.limited (r.inputs ho hk ht)
  induction j generalizing y with
  | zero =>
    refine ⟨0,le_rfl,⟨hx.1,hx.2.trans hy.2⟩,?_⟩
    simpa only [Nat.cast_zero,zero_mul,add_zero] using h.local_cost ho hj hx.1 hx.2 hy.2
  | succ j ih =>
    by_cases ha : R (j+1) ≤ x
    · exact ⟨_,le_rfl,⟨ha,hx.2.trans hy.2⟩,(h.local_cost ho hj ha hx.2 hy.2).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) h.positive))⟩
    have hu := not_le.mp ha
    have hj' := Nat.le_of_succ_le hj
    have hit := r.incoming (show j < r.k from hj)
    have out := r.outgoing (show j < r.k from hj)
    obtain ⟨i,hi,ht,hb⟩ := ih hj' hit ⟨hx.1,hu.le⟩
    have h₀ := he (j+1) hj y hy
    have h₁ := he (j+1) hj _ out
    have h₂ := he j hj' _ hit
    have h₃ := he i (hi.trans hj') x ht
    refine ⟨i,hi.trans (Nat.le_succ j),ht,?_⟩
    have hlocal := h.local_cost ho hj le_rfl hy.1 hy.2
    have hins := h.insert j hj
    have hfirst := (Force.PairHeat.tri μ₀ h₁ h₂ h₃ _).trans (add_le_add hins hb)
    have hmove := (h₁.compare_sub h₃ μ₀ hy.1).trans hfirst
    refine (Force.PairHeat.tri μ₀ h₀ h₁ h₃ _).trans ((add_le_add hlocal hmove).trans_eq ?_)
    push_cast
    ring

end Critical.Shield.Alarm.Visit.Retained
