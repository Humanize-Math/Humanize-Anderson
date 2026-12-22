import Critical.JointHistory
import Critical.AlarmRegion

/-! A same-scale local packing bound controls the occupied volume at
all larger scales. Integrate the overlap of dilated active balls, then
return to the physical balls at the cell radius. -/
noncomputable section
namespace Critical.Seed.Cover
open PAM4D FixedMass MeasureTheory Metric Set
open scoped FixedMass
open Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 320000

variable {w D R K : ℝ} (p : Cover w) (a : Fin p.n → Prop)

def litNear (x : UnitTorus) (r : ℝ) :=
  (Finset.univ.filter (fun i => x ∈ ball (p.center i) r)).filter a

def localCount (D K : ℝ) : Prop :=
  ∀ x, ((p.litNear a x (D*w)).card:ℝ) ≤ K

theorem litNear_iff (i : Fin p.n) (x : UnitTorus) (r : ℝ) :
    i ∈ p.litNear a x r ↔ dist x (p.center i) < r ∧ a i := by
  simp [litNear]

theorem inflating (hw : 0 < w) (hd : 0 < D) (hu : D*w ≤ 1/2)
    (hk : 0 ≤ K) (hr : 0 < R) (x : UnitTorus) (h : p.localCount a D K) :
    ((p.litNear a x R).card:ℝ)*(2*(D*w))^4 ≤ K*(2*(D*w+R))^4 := by
  let I := p.litNear a x R
  let f (i : Fin p.n) : UnitTorus → ℝ := (ball (p.center i) (D*w)).indicator (fun _ => 1)
  let g : UnitTorus → ℝ := (ball x (D*w+R)).indicator (fun _ => K)
  have hf (i) : Integrable (f i) volume :=
    (integrable_const _).indicator measurableSet_ball
  have hg : Integrable g volume := (integrable_const _).indicator measurableSet_ball
  have he (y) : (∑ i ∈ I, f i y) ≤ g y := by
    by_cases hy : y ∈ ball x (D*w+R)
    · rw [show g y = K from indicator_of_mem hy _]
      simp only [f, indicator, Finset.sum_boole]
      apply le_trans _ (h y)
      apply Nat.cast_le.mpr
      refine Finset.card_le_card fun i hi => (p.litNear_iff a i y _).mpr ?_
      obtain ⟨hi',hy'⟩ := Finset.mem_filter.mp hi
      exact ⟨hy',((p.litNear_iff a i x _).mp hi').2⟩
    rw [show g y = 0 from indicator_of_not_mem hy _]
    refine le_of_eq (Finset.sum_eq_zero fun i hi => indicator_of_not_mem (fun hy' => hy ?_) _)
    have h₁ := ((p.litNear_iff a i x _).mp hi).1
    rw [dist_comm] at h₁
    exact (dist_triangle y (p.center i) x).trans_lt (add_lt_add hy' h₁)
  have hi := integral_mono (integrable_finset_sum I (fun i _ => hf i)) hg
    (show (fun y => ∑ i ∈ I, f i y) ≤ g from he)
  rw [integral_finset_sum _ (fun i _ => hf i)] at hi
  simp only [f,g,integral_indicator_const _ measurableSet_ball,smul_eq_mul,mul_one,
    ball_small _ (mul_pos hd hw) hu,Finset.sum_const,nsmul_eq_mul] at hi
  refine hi.trans ?_
  rw [mul_comm _ K]
  exact mul_le_mul_of_nonneg_left (ball_upper _ (by positivity)) hk

theorem occupied (hw : 0 < w) (hd : 0 < D) (hu : D*w ≤ 1/2)
    (hk : 0 ≤ K) (hr : 0 < R) (x : UnitTorus) (h : p.localCount a D K) :
    volume.real {y | dist y x ≤ R ∧ a (p.label y)} ≤
      256*K*(D*w+(R+2*w))^4/D^4 := by
  let I := p.litNear a x (R+2*w)
  have hsub : {y | dist y x ≤ R ∧ a (p.label y)} ⊆
      ⋃ i ∈ I, ball (p.center i) (2*w) := by
    rintro y ⟨hy,hz⟩
    rw [dist_comm] at hy
    refine mem_iUnion₂.mpr ⟨p.label y,(p.litNear_iff a _ x _).mpr ⟨?_,hz⟩,?_⟩
    · exact (dist_triangle x y _).trans_lt (add_lt_add_of_le_of_lt hy
        ((p.near y).trans_lt (by linarith only [hw])))
    exact (p.near y).trans_lt (by linarith only [hw])
  refine (measureReal_mono hsub).trans ((measureReal_biUnion_finset_le I _).trans
    ((Finset.sum_le_sum (fun i _ => ball_upper (p.center i)
      (by positivity : 0 < 2*w))).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,le_div_iff₀ (by positivity : 0 < D^4)]
  have he := p.inflating a hw hd hu hk (by positivity : 0 < R+2*w) x h
  change (I.card:ℝ)*(2*(D*w))^4 ≤ _ at he
  linarith only [he]

end Critical.Seed.Cover

