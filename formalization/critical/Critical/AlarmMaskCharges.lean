import Critical.AlarmMaskPrice

/-! Testing the sparse charge with its own vector, rescaled by
the size of a cell, gives a summable family in the norm needed
for the resolvent identity. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable (x : Series v z)

theorem charges (hr : ∀ n, (v n).p.Origin W φ L B) (sp : Sparse W v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (d : ℕ) (f : EuclideanRealL2) :
    x.Charges d f := by
  obtain ⟨r,hs,hp,he⟩ := x.prices hr sp hj d f
  refine ⟨fun i => 2*r i,hs.mul_left _,fun i => ?_⟩
  filter_upwards [he i,hj.eventually (eventually_gt_atTop (d+i))] with n hn hi
  let t := (v n).time
  let s := ((x.track n).level (d+i+1)).s
  let e := (shrink q^(d+i))^2
  let u := (x.track n).cell d i f
  have ht : 0 < t := (windows v z n).pos
  have h₀ : 0 ≤ e := sq_nonneg _
  have h₁ : e ≤ 1 := pow_le_one₀ (pow_nonneg (shrink_pos q).le _)
    (pow_le_one₀ (shrink_pos q).le (shrink_lt q).le)
  have he' : s ≤ t*e := by
    have hh := (v n).relative_size hi
    rw [Visit.cellRadius,Real.sq_sqrt ((v n).p.r.pos _).le] at hh
    unfold s
    rw [Track.exact_time]
    exact hh
  have hR : ‖e • u‖ = e*‖u‖ := by rw [norm_smul,Real.norm_of_nonneg h₀]
  have h := hn (e • u) (norm_nonneg u) (hR.trans_le
    (mul_le_of_le_one_left (norm_nonneg _) h₁)) (fun y =>
      (norm_restrictedTorusL2_le_global _ _ _).trans_eq (hR.trans (mul_comm _ _)))
  rw [(v n).half_pair (sp.regular n) (hr n)] at h
  change ‖t*(⟪e • u,u⟫_ℂ).re‖ ≤ (‖u‖+‖u‖)*r i at h
  rw [← real_pair,real_inner_smul_left,real_inner_self_eq_norm_sq,
    Real.norm_of_nonneg (by positivity)] at h
  change s*‖u‖ ≤ 2*r i
  rcases (norm_nonneg u).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    exact mul_nonneg zero_le_two (hp _)
  apply le_of_mul_le_mul_right _ hz
  calc
    _ = s*‖u‖^2 := by ring
    _ ≤ t*e*‖u‖^2 := mul_le_mul_of_nonneg_right he' (sq_nonneg _)
    _ = t*(e*‖u‖^2) := mul_assoc _ _ _
    _ ≤ _ := h.trans_eq (by ring)

end Series
end Critical.Shield.Alarm

