import Critical.AlarmMaskCharges
import Critical.AlarmMaskSolution

/-! Local mass of a heat-regularized moving test and sparse domination
of every term in the finite identity on a growing mesh. -/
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


private theorem cut_add (y : UnitTorus) (r : ℝ) (u v : UnitTorusL2) :
    ‖HalfMask.cut y r u‖ ≤ ‖HalfMask.cut y r v‖ + ‖u-v‖ := by
  let S := Metric.closedBall y r
  have he (f : UnitTorusL2) : ⇑(HalfMask.cut y r f) =ᵐ[(volume : Measure UnitTorus)]
      S.indicator f := by unfold HalfMask.cut; exact MemLp.coeFn_toLp _
  rw [add_comm]
  refine (sub_le_iff_le_add.mp (norm_sub_norm_le (HalfMask.cut y r u)
    (HalfMask.cut y r v))).trans (add_le_add ?_ le_rfl)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he u,he v,Lp.coeFn_sub u v,
    Lp.coeFn_sub (HalfMask.cut y r u) (HalfMask.cut y r v)] with z hu hv hh hz
  rw [hz,Pi.sub_apply,hu,hv,hh,Pi.sub_apply]
  by_cases hs : z ∈ S
  · rw [Set.indicator_of_mem hs,Set.indicator_of_mem hs]
  · rw [Set.indicator_of_not_mem hs,Set.indicator_of_not_mem hs,sub_zero,norm_zero]
    exact norm_nonneg _

namespace Series.Aligned
variable {x : Series v z} {a : TestingScale (windows v z)}
    (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)

include b hr

theorem mass (k : RareWeakPDETest) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ n in atTop, ∀ j i : ℕ, i < j → d+i < (v n).j →
      ∀ y, ‖HalfMask.cut y (2*(v n).cellRadius (d+i))
        (x.distorted d a false (j,n) k.asLp)‖ ≤ F*(shrink q^(d+i))^2 := by
  obtain ⟨C,hC,hc⟩ := x.ball_uniform hr a.period k
  let D := 10*q.setup.δ
  let E := TestingScale.energy k
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have hE : 0 ≤ E := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha := b.pos
  refine ⟨4*C+(4+a.α)/D*E,by positivity,?_⟩
  filter_upwards [hc,a.ready k] with n hn hm j i hij hi y
  let w := (v n).cellRadius (d+i)
  let t := (v n).time
  let s := ((x.track n).level (d+j)).s
  let e := (shrink q^(d+i))^2
  have ht : 0 < t := (windows v z n).pos
  have hw : 0 < w := (v n).cellRadius_pos _
  have hs : s ≤ w^2 := by
    unfold s w
    rw [Visit.cellRadius,Real.sq_sqrt ((v n).p.r.pos _).le,Track.exact_time]
    exact (v n).p.r.increasing (Nat.succ_le_succ (Nat.sub_le_sub_left
      (show d+i+1 ≤ d+j by omega) _))
      ((Nat.succ_le_succ (Nat.sub_le _ _)).trans (v n).inside)
  have hlo : Real.sqrt s ≤ 2*w :=
    ((Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq hw.le)).trans (by linarith only [hw])
  have hrw : w^2 ≤ t*e := (v n).relative_size hi
  refine (cut_add y _ _ (x.inverseLift d (j,n) k.asLp)).trans ?_
  rw [add_mul]
  refine add_le_add ((hn d j y _ hlo).trans ?_) ?_
  · rw [mul_comm (4:ℝ) C,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mpr ?_) hC
    change (2*w)^2 ≤ 4*e*t
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hrw (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨u,hu,_,_,hb⟩ := hm
  let r := (x.track n).medium (d+j)
  obtain ⟨G,hG,hk,_⟩ := (hr n).reference ((v n).j-(d+j))
  have hh := r.test_approx hG (hk.trans (matrixKinetic_eq_heat hG)) hd b.pos.le u
  rw [hu] at hh
  rw [b.apply]
  refine hh.trans ?_
  rw [mul_assoc ((4+a.α)/D)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hh' : t * ‖bareDomainOperator 1 u‖ ≤ E := hb
  refine (mul_le_mul_of_nonneg_right (hs.trans hrw) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh' (sq_nonneg _)

theorem costs (sp : Sparse W v z) (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (f : EuclideanRealL2) (k : RareWeakPDETest) :
    ∃ r : ℕ → ℝ, Summable r ∧
      ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖x.cost d f a false k i p‖ ≤ r i := by
  obtain ⟨r,hs,_,he⟩ := x.prices hr sp hj d f
  obtain ⟨F,hF,hf⟩ := b.mass hr k
  let U := Medium.ceiling a.α (10*q.setup.δ)*‖k.asLp‖
  refine ⟨fun i => (F+U)*r i,hs.mul_left _,?_⟩
  filter_upwards [b.size hr,iterated_second.eventually hf,
    show ∀ᶠ p in rareIteratedLimit, ∀ i ∈ Finset.range p.1, d+i < (v p.2).j ∧
      (let T := (v p.2).half W (sp.regular p.2) (z p.2) (d+i)
       ∀ (k : UnitTorusL2) {F U : ℝ}, 0 ≤ F → ‖k‖ ≤ U →
         (∀ y, ‖HalfMask.cut y (2*(v p.2).cellRadius (d+i)) k‖ ≤ F*(shrink q^(d+i))^2) →
         ‖⟪T k,T ((x.track p.2).u d f)⟫_ℝ‖ ≤ (F+U)*r i) from
      Filter.eventually_curry_iff.mpr (.of_forall fun j => (Finset.eventually_all (Finset.range j)).mpr
        fun i _ => (hj.eventually (eventually_gt_atTop (d+i))).and (he i))]
    with p hu h₁ h₂ i hi
  obtain ⟨hj',h⟩ := h₂ i (Finset.mem_range.mpr hi)
  rw [x.cost_half d f a false hr sp]
  exact h _ hF ((x.distorted d a false p).le_of_opNorm_le hu _) (h₁ p.1 i hi hj')

end Series.Aligned
end Critical.Shield.Alarm

