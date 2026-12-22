import Critical.AlarmMaskSum
import Critical.AlarmMaskStrong

/-! Localize at a precision chosen separately for each fixed depth.
The factor from the volume of a cell cancels the inverse squared
radius in the mask. Only the Morrey mass remains in the series. -/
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


namespace Visit

theorem relative_width (b : Visit (law P : Measure (Space Ω)) scope) (c : Lens) {i : ℕ}
    (hi : i < b.j) (hh : |c.width|/(shrink q*shrink q^i)+2 < b.p.i.length) :
    b.radius*c.width + 2*b.cellRadius i < b.p.i.length*b.cellRadius i := by
  have ha := shrink_pos q
  have hb := b.radius_pos
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hh (b.cellRadius_pos _))
  rw [add_mul]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) hb.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.cellRadii hi).1 (by positivity))
  exact le_of_eq (by field_simp; ring)

theorem relative_size (b : Visit (law P : Measure (Space Ω)) scope) {i : ℕ} (hi : i < b.j) :
    b.cellRadius i^2 ≤ b.time*(shrink q^i)^2 := by
  have h := pow_le_pow_left₀ (b.cellRadius_pos i).le (b.cellRadii hi).2 2
  have ht : 0 < b.time := b.p.r.pos _
  rwa [mul_pow,radius,Real.sq_sqrt ht.le] at h

end Visit

private theorem scale_price {a w r M K T U F z : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hK : 0 ≤ K) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hF : 0 ≤ F) (ht : T ≤ Real.sqrt M/(a*w))
    (hz : z ≤ T^2 * (K * (F*w^2) * r + U * (r*w^2))) :
    z ≤ (F+U)*((M/a^2*(K+1))*r) := by
  refine hz.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT ht 2)
    (by positivity)).trans ?_)
  rw [div_pow,Real.sq_sqrt hM]
  calc
    _ = M/a^2*((K*F+U)*r) := by field_simp; ring
    _ ≤ M/a^2*(((F+U)*(K+1))*r) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by nlinarith only [hF,mul_nonneg hK hU]) hr) (by positivity)
    _ = _ := by ring

namespace Series
variable (x : Series v z)

theorem prices (hr : ∀ n, (v n).p.Origin W φ L B) (sp : Sparse W v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (d : ℕ) (f : EuclideanRealL2) :
    ∃ r : ℕ → ℝ, Summable r ∧ (∀ i, 0 ≤ r i) ∧ ∀ i : ℕ, ∀ᶠ n in atTop,
      let T := (v n).half W (sp.regular n) (z n) (d+i)
      ∀ (k : UnitTorusL2) {F U : ℝ}, 0 ≤ F → ‖k‖ ≤ U →
        (∀ y, ‖HalfMask.cut y (2*(v n).cellRadius (d+i)) k‖ ≤ F*(shrink q^(d+i))^2) →
        ‖⟪T k,T ((x.track n).u d f)⟫_ℝ‖ ≤ (F+U)*r i := by
  obtain ⟨s,hs,hp,he⟩ := x.small_mass hr sp.large d f
  obtain ⟨K₀,hK₀⟩ := sp.bounded
  let K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have ha := shrink_pos q
  have hM := q.setup.nonneg
  refine ⟨fun i => (q.setup.M/shrink q^2*(K+1))*s i,hs.mul_left _,fun i =>
    mul_nonneg (by positivity) (hp i).le,fun i => ?_⟩
  let w := shrink q^(d+i)
  have hw : 0 < w := pow_pos ha _
  obtain ⟨c,hc⟩ := x.localize hr sp.small f (mul_pos (hp i) (sq_pos_of_pos hw))
  filter_upwards [hc,he i,hK₀,hj.eventually (eventually_gt_atTop (d+i)),
    sp.large.eventually (eventually_gt_atTop (|c.width|/(shrink q*w)+2))]
    with n hn hm hk hi hℓ T k F U hF hU hv
  have hu := (norm_nonneg _).trans hU
  have hh := (v n).local_pair (W := W) (sp.regular n) (z n) (d+i) c
    ((x.track n).u d f) (hp i).le ((hk _ ((v n).prev_lt hi)).trans (le_max_left _ 0))
    ((v n).relative_width c hi hℓ) (hm hi) (hn.2 d)
  refine scale_price ha hw (hp i).le hM hK (norm_nonneg T) hu hF
    ((v n).half_norm _ _ _) ?_
  refine (hh.2 k (mul_nonneg hF (sq_nonneg _)) hv).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hU
    (mul_nonneg (hp i).le (sq_nonneg _)))) (sq_nonneg _)

end Series
end Critical.Shield.Alarm

