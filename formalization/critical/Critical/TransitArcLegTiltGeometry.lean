import Critical.TransitArcLegTailCosts
import Critical.JointOffTriple

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass
open Shield.Alarm.OffBall.Source
set_option maxHeartbeats 260000

variable {γ κ ρ w R N ξ C α : ℝ} {x y z p q : UnitTorus}

structure StripRates (γ κ ρ : ℝ) : Prop where
  positive : 0 < ρ
  space : 12*ρ ≤ γ
  window : 12*ρ ≤ κ

theorem strip_rates (hg : 0 < γ) (hk : 0 < κ) : ∃ ρ, StripRates γ κ ρ := by
  refine ⟨min γ κ/12,by positivity,?_,?_⟩
  · linarith only [min_le_left γ κ]
  linarith only [min_le_right γ κ]

theorem StripRates.close (e : StripRates γ κ ρ) (hr : 0 ≤ R) (hw : 0 < w) :
    edge γ w p z * localTail κ w (R/2) ≤ localTail ρ w R := by
  have hg : 0 ≤ γ := by linarith only [e.positive,e.space]
  have h₀ : edge γ w p z ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hh : 0 ≤ localTail κ w (R/2) := by unfold localTail; positivity
  refine (mul_le_of_le_one_left hh h₀).trans (add_le_add (Real.exp_le_exp.mpr ?_) le_rfl)
  rw [div_right_comm R]
  linarith only [mul_le_mul_of_nonneg_right e.window (div_nonneg hr hw.le),
    mul_nonneg e.positive.le (div_nonneg hr hw.le)]

theorem StripRates.far (e : StripRates γ κ ρ) (hR : 24*w ≤ R) (hw : 0 < w)
    (hp : dist p x ≤ w) (hd : ¬ (dist z x ≤ R/8 ∧ dist q z ≤ R/12)) :
    edge γ w p z * edge (2*κ) w z q ≤ localTail ρ w R := by
  unfold edge localTail
  rw [← Real.exp_add]
  refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (by positivity)
  have he : R ≤ 12*(dist p z+dist z q) := by
    by_contra! h
    apply hd
    rw [dist_comm q z]
    constructor <;> linarith only [h,hp,hR,dist_nonneg (x:=p) (y:=z),dist_nonneg (x:=z) (y:=q),
      dist_triangle z p x,dist_comm p z]
  simp only [← mul_div_assoc,← add_div]
  rw [div_le_div_iff_of_pos_right hw]
  linarith only [mul_le_mul_of_nonneg_left he e.positive.le,
    mul_le_mul_of_nonneg_right e.space (dist_nonneg (x:=p) (y:=z)),
    mul_le_mul_of_nonneg_right e.window (dist_nonneg (x:=z) (y:=q)),
    mul_nonneg e.positive.le (dist_nonneg (x:=z) (y:=q))]

theorem StripRates.bound (e : StripRates γ κ ρ) (hf : TailWindow C α ξ κ N)
    (hw : 0 < w) (hp : dist p x ≤ w) (hq : dist q y ≤ w) (z : UnitTorus) :
    edge γ w p z * (2*N^(ξ/32)*edge (2*κ) w z q) ≤ legLimit ξ N * edge (2*ρ) w x y := by
  have hn := zero_lt_one.trans_le hf.large
  have hh : dist x y/w ≤ dist p z/w + dist z q/w + 2 := by
    rw [← add_div,div_le_iff₀ hw,add_mul,div_mul_cancel₀ _ hw.ne']
    linarith only [dist_triangle x p y,dist_triangle p z y,dist_triangle z q y,hq,hp,dist_comm x p]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf.price
    (show 0 ≤ edge (2*ρ) w x y from (Real.exp_pos _).le))
  unfold edge
  rw [mul_left_comm,mul_assoc (2*_ : ℝ) (Real.exp _),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have hs : 2*ρ ≤ γ := by linarith only [e.space,e.positive]
  have ht : ρ ≤ κ := by linarith only [e.window,e.positive]
  linarith only [mul_le_mul_of_nonneg_left hh e.positive.le,
    mul_le_mul_of_nonneg_right hs (div_nonneg (dist_nonneg (x:=p) (y:=z)) hw.le),
    mul_le_mul_of_nonneg_right ht (div_nonneg (dist_nonneg (x:=z) (y:=q)) hw.le),ht]

end Critical.LinearFlow.Meter
