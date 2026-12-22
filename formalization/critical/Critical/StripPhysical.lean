import Critical.StripStrict
import Critical.ClockReading

/-! At any interior length, variance and the bare clock already
control both physical constants in the endpoint expansion. -/
noncomputable section
namespace Critical.Trajectory.Body
open Filter Set Chart FixedMass TwoLoop
open scoped FixedMass Topology
set_option maxHeartbeats 260000
variable {x : Body} {L M N D δ u y β J K : ℝ} {e : Endpoint}

structure AtPoint (e : Endpoint) (M : ℝ) (x : Body) : Prop where
  length : e.L = M
  clock : 1/(e.D*e.q) = Body.clock x
  variance : e.q = x.2.1^2

theorem AtPoint.physical (h : AtPoint e M x) : e.physical = deviation M x := by
  rw [Endpoint.physical,h.length,h.clock,deviation]

theorem AtPoint.bounds (h : AtPoint e M x) (hx : Safe β J M x) (hb : β ≤ 1)
    (hn : 0 < N) (hm : N ≤ M) :
    e.q ≤ 64/N ∧ e.D ≤ 1 ∧ 1/e.D ≤ 128 := by
  have hp := hn.trans_le hm
  obtain ⟨hl,hu⟩ := hx.strength
  have ha := pow_le_pow_left₀ Real.pi_nonneg hl 2
  have hz := pow_le_pow_left₀ (Real.pi_pos.le.trans hl) hu 2
  rw [mul_pow,Real.sq_sqrt hp.le,← h.variance] at ha hz
  have h₀ : 4 ≤ e.q*M := by nlinarith only [ha,Real.two_le_pi]
  have h₁ : e.q*M ≤ 64 := hz.trans
    ((pow_le_pow_left₀ (by positivity) (show 2*Real.pi ≤ 8 by
      linarith only [Real.pi_le_four]) 2).trans (by norm_num))
  have hc : |Body.clock x/M - 1| ≤ 2*β/1000 := hx.clock
  have hv : M/2 ≤ Body.clock x ∧ Body.clock x ≤ 2*M := by
    have hh := abs_le.mp hc
    have he := (le_div_iff₀ hp).mp (show (1:ℝ)/2 ≤ Body.clock x/M by linarith only [hh,hb])
    exact ⟨by linarith only [he],(div_le_iff₀ hp).mp (by linarith only [hh,hb])⟩
  have hi : e.q*Body.clock x = 1/e.D := by
    rw [← h.clock]
    have hq := e.hq
    have hd := e.hD
    field_simp
    exact mul_comm _ _
  have hh : 1 ≤ 1/e.D := by
    rw [← hi]
    linarith only [h₀,mul_le_mul_of_nonneg_left hv.1 e.hq.le]
  refine ⟨(le_div_iff₀ hn).mpr ((mul_le_mul_of_nonneg_left hm e.hq.le).trans h₁),
    by simpa only [one_mul] using (le_div_iff₀ e.hD).mp hh,?_⟩
  rw [← hi]
  linarith only [h₁,mul_le_mul_of_nonneg_left hv.2 e.hq.le]

theorem AtPoint.price (h : AtPoint e M x) (hx : Safe β J M x) (hb : β ≤ 1)
    (hm : N ≤ M) (hu : M ≤ 4*N) (ht : Measured e K N δ)
    (hK : 1 ≤ K) (hD : K ≤ D) (hd : 128 ≤ D) (hs : RangeOK K D N δ) :
    ∃ z : Endpoint, z.physical = deviation M x ∧ z.run = e.run ∧
      z.D = e.D ∧ z.A = e.A ∧ z.penalty ≤ Endpoint.charge D*N^(-δ) := by
  have hn := zero_lt_one.trans_le hs.large
  obtain ⟨hq,h₁,h₂⟩ := h.bounds hx hb hn hm
  obtain ⟨o⟩ := ht.flow
  obtain ⟨z,hr,hD',ha,hL,hq',he⟩ := hs.replace hK hD (h.length.le.trans hu)
    (hq.trans (div_le_div_of_nonneg_right (by linarith only [hd]) hn.le))
    (h₁.trans (hK.trans hD)) (h₂.trans hd) ht.start ht.constant ht.cubic.bound ht.trace.bound o
  exact ⟨z,by rw [← h.physical,Endpoint.physical,Endpoint.physical,hD',hq',hL],hr,hD',ha,he⟩

end Critical.Trajectory.Body
