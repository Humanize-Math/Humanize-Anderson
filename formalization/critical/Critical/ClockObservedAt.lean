import Critical.TransitNeighbors

/-! Two pieces of a descent need not have the same endpoints for
their internal observations. If we measure the two outer states at
one common time, their readings can be compared through the actual
deviations of those states. -/
noncomputable section
namespace Critical.Trajectory.Body
open Filter Set Chart FixedMass TwoLoop
open scoped FixedMass Topology
set_option maxHeartbeats 320000

private theorem clock_right {x y : ℝ} (hy : 1 ≤ y) (h : y ≤ x) :
    x-y ≤ 3*(couplingClock x-couplingClock y) := by
  have hp := zero_lt_one.trans_le hy
  have hx := hp.trans_le h
  have hh := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at hh
  have hu : x/y ≤ x-y+1 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]
  unfold couplingClock
  linarith only [h,hh,hu]

private theorem inverse_unit {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |x-y| ≤ 3*|couplingClock x-couplingClock y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (clock_right hy h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  rw [abs_sub_comm x,abs_sub_comm (couplingClock x),abs_of_nonneg (sub_nonneg.mpr h)]
  exact (clock_right hx h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

variable {M N K D δ t β J L B : ℝ} {x y : Body}

def ObservedAt (x : Body) (L N K δ B t : ℝ) : Prop :=
  ∃ e : Endpoint, AtPoint e L x ∧ Measured e K N δ ∧
    e.A = e.D*B ∧ e.run.time e.run.n = t

theorem ObservedAt.read (h : ObservedAt x L N K δ B t)
    (hx : Safe β J L x) (hb : β ≤ 1) (hl : N ≤ L) (hu : L ≤ 4*N)
    (hk : 1 ≤ K) (hd : K ≤ D) (hc : 128 ≤ D) (hs : RangeOK K D N δ) :
    ∃ e : Endpoint, AtPoint e L x ∧ Measured e K N δ ∧
      e.A = e.D*B ∧ e.run.time e.run.n = t ∧
      |couplingClock (e.run.value e.run.n) + t - (deviation L x + (5/8-B))| ≤
        Endpoint.charge D*N^(-δ) := by
  obtain ⟨e,he,hm,ha,ht⟩ := h
  obtain ⟨z,hx,hr,hD,hA,hp⟩ := he.price hx hb hl hu hm hk hd hc hs
  refine ⟨e,he,hm,ha,ht,?_⟩
  have h := z.initial.trans hp
  rw [Run.term,hr,ht,hx,Endpoint.finite,finitePart,hA,hD,ha,mul_div_cancel_left₀ _ e.hD.ne'] at h
  exact h

theorem ObservedAt.pair (hx : ObservedAt x L N K δ B t)
    (hy : ObservedAt y N N K δ B t)
    (hs : Safe β J L x) (hz : Safe β J N y)
    (hb : β ≤ 1) (hl : N ≤ L) (hu : L ≤ 4*N)
    (hk : 1 ≤ K) (hd : K ≤ D) (hc : 128 ≤ D) (hw : RangeOK K D N δ)
    (hgap : |deviation N y - deviation L x| ≤ M*N^(-δ)) :
    ∃ e f : Endpoint, AtPoint e N y ∧ AtPoint f L x ∧
      Measured e K N δ ∧ Measured f K N δ ∧
      e.A = e.D*B ∧ f.A = f.D*B ∧ e.run.time e.run.n = f.run.time f.run.n ∧
      |e.run.value e.run.n - f.run.value f.run.n| ≤
        3*(2*Endpoint.charge D+M)*N^(-δ) := by
  obtain ⟨e,he,me,ae,te,h₁⟩ := hy.read hz hb le_rfl (hl.trans hu) hk hd hc hw
  obtain ⟨f,hf,mf,af,tf,h₂⟩ := hx.read hs hb hl hu hk hd hc hw
  refine ⟨e,f,he,hf,me,mf,ae,af,te.trans tf.symm,
    (inverse_unit (e.run.large _ le_rfl) (f.run.large _ le_rfl)).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp hgap]

end Critical.Trajectory.Body
