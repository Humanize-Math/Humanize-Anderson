import Critical.JointOffSum

/-! Geometric times on an actual retained path and the cost of each
completed arc with its subsequent jump. Every log radius up to the
cut is included, also when the final step of the mesh is shortened. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : v.Retained) {j : ℕ} {x : ℝ}

variable {R T H J C f z₁ c K : ℝ} (d : Probe R T)

def stride (s : Setup β) := Real.log (Collar.ratio s)

theorem stride_pos (s : Setup β) : 0 < stride s := Real.log_pos (Collar.ratio_large s)

theorem log_step (hj : j < r.k) :
    r.logRadius (j+1) = r.logRadius j + stride q.setup := by
  have he := Collar.full_step v.p.r j ((Nat.succ_le_of_lt hj).trans_lt
    (r.prior.trans_lt v.inside))
  have hs := zero_lt_one.trans (Collar.ratio_large q.setup)
  rw [Visit.Retained.logRadius,if_pos (show j+1 ≤ r.k from hj),
    Visit.Retained.logRadius,if_pos hj.le]
  change Real.log (Collar.radius _ _) = _
  rw [he,Collar.fullRadius,Real.log_mul hs.ne' (Real.sqrt_pos.mpr (v.p.r.pos j)).ne',add_comm]
  rfl

theorem duration (hj : j ≤ r.k) : r.logRadius (j+1)-r.logRadius j ≤ 1 := by
  let a := Real.sqrt (v.p.r.t j)
  have ha : 0 < a := Real.sqrt_pos.mpr (v.p.r.pos _)
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hi := interval m r hj (right_mem_Icc.mpr (r.ordered _ hj))
  have he := (Real.le_sqrt_of_sq_le hi.2).trans (Collar.radius_bounds v.p.r j hj').1
  have he' : Real.exp (r.logRadius (j+1)) ≤ 2*a :=
    he.trans (mul_le_mul_of_nonneg_right (Collar.ratio_small _) ha.le)
  have hm := Real.log_le_log (Real.exp_pos _) he'
  rw [Real.log_exp,Real.log_mul (by norm_num) ha.ne'] at hm
  have hh : r.logRadius j = Real.log a := by rw [Visit.Retained.logRadius,if_pos hj]
  rw [hh]
  linarith only [hm,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem log_order {i j : ℕ} (h : i ≤ j) (hj : j ≤ r.k+1) : r.logRadius i ≤ r.logRadius j := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans (r.ordered k (Nat.le_of_succ_le_succ hj))

theorem Prices.step (h : Prices r d H C J f z₁ c K)
    {a : ℝ} (hj : j < r.k) (ha : a ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (hb : Real.exp (r.logRadius (j+1)) ≤ R)
    (hl : 1+|Real.log (Real.exp (r.logRadius (j+1))/R)| ≤ H*(1+Real.log v.p.i.length))
    (hs : SmallArc r j a (r.logRadius (j+1)) f z₁ c K) :
    let b := r.logRadius (j+1)
    (supply P).real {z | price (C+C) v.p.i.length (Real.exp b/R) <
      |reading r d (j+1) b z - reading r d j a z|} ≤ 5*Real.exp (-(J*v.p.i.length)) := by
  intro b
  have h₁ := h.arc hj.le (Icc_subset_Icc ha.1 le_rfl) ha.2
    ((sub_le_sub_left ha.1 _).trans (duration r hj.le)) hb hl hs
  have h₂ := h.jump hj hb hl
  have hu := (measureReal_union_le _ _).trans (add_le_add h₁ h₂)
  refine (measureReal_mono ?_).trans (hu.trans_eq (by ring))
  intro z hz
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp (show ¬ (_ ∨ _) from hn)
  simp only [Set.mem_setOf_eq,← price_sum] at hz
  apply not_lt_of_ge _ hz
  exact (abs_sub_le _ (reading r d j b z) _).trans (add_le_add (le_of_not_gt hr) (le_of_not_gt hl))

end Critical.Shield.Alarm.OffBall.Source
