import PaperAlignment.PrefixCharge

/-! Move the unsmoothed scalar variance between any two points on a
prefix, including two distinct one-sided values at a decision. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance paperChargeMoveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

variable {r : Track v}

open Force

theorem Advance.step_charge (h : r.Advance K e u) (ho : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : r.logRadius j ≤ x) (hxy : x ≤ y) (hy : y ≤ r.logRadius (j+1)) (hu : y ≤ u) :
    |PairHeat.charge μ₀ (r.field j y) - PairHeat.charge μ₀ (r.field j x)| ≤ 2*K*(y-x) := by
  have he := r.partial_segment ho hj
  have hv := Force.PairHeat.displace (μ := μ₀) (K := K) he ⟨hx,hxy.trans hy⟩ hxy hy
  have h₀ : x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨hx,hxy.trans hy⟩
  have h₁ : y ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨hx.trans hxy,hy⟩
  simp only [Function.comp_apply,clipTime,Force.fixTime_same h₀,Force.fixTime_same h₁] at hv
  refine (charge_range_bound (P:=P) (r.mean_inputs ho hj h₁) (r.mean_inputs ho hj h₀) y).trans
    (hv ?_)
  intro t ht
  have ht' : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨hx.trans ht.1,ht.2.trans hy⟩
  rw [Force.fixTime_same ht']
  exact h.motion j hj t ht' (ht.2.trans hu)

theorem Advance.joint_charge (h : r.Advance K e u) (ho : v.p.Origin W φ L B) (hj : j < r.k) :
    let t := r.logRadius (j+1)
    |PairHeat.charge μ₀ (r.field (j+1) t) - PairHeat.charge μ₀ (r.field j t)| ≤ e := by
  intro t
  exact (charge_range_bound (P:=P) (r.mean_inputs ho hj (r.outgoing hj))
    (r.mean_inputs ho hj.le (r.incoming hj)) t).trans (h.insert j hj)

theorem Advance.interval_charge (h : r.Advance K e u) (ho : v.p.Origin W φ L B)
    (hij : i ≤ j) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius i) (r.logRadius (i+1)))
    (hy : y ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (hxy : x ≤ y) (hu : y ≤ u) :
    |PairHeat.charge μ₀ (r.field j y) - PairHeat.charge μ₀ (r.field i x)| ≤
      2*K*(y-x) + j*e := by
  induction hij generalizing y with
  | refl =>
    exact (h.step_charge ho hj hx.1 hxy hy.2 hu).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) h.positive))
  | @step j hij ih =>
    have h₀ : x ≤ r.logRadius (j+1) := by
      exact hx.2.trans (Real.log_le_log (Real.sqrt_pos.mpr (v.p.r.pos _))
        (Real.sqrt_le_sqrt (v.p.r.increasing (Nat.succ_le_succ hij)
          ((hj.trans r.prior).trans v.inside.le))))
    have hi := ih (Nat.le_of_succ_le hj) (r.incoming hj) h₀ (hy.1.trans hu)
    have h₁ := h.joint_charge ho hj
    have h₂ := h.step_charge ho hj le_rfl hy.1 hy.2 hu
    rw [Nat.cast_succ]
    let f (l : ℕ) (s : ℝ) := PairHeat.charge μ₀ (r.field l s)
    let t := r.logRadius (j+1)
    refine (abs_sub_le (f (j+1) y) (f (j+1) t) (f i x)).trans ?_
    refine (add_le_add h₂ ((abs_sub_le (f (j+1) t) (f j t) (f i x)).trans
      (add_le_add h₁ hi))).trans_eq ?_
    rw [Nat.succ_eq_add_one]
    ring

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
