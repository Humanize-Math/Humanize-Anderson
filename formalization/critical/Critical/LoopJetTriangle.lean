import Critical.LoopJetWeight

/-! The second half of the integration triangle compares two integrable
large-time remainders. The two universal logarithmic terms cancel. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

structure Signs (m : UnitTorusMollifier) where
  a : UnitTorusMollifier
  b : UnitTorusMollifier
  K : ℝ
  pos : 0 < K
  eq : ∀ x, velocity m x = K * (a.φ x - b.φ x)

theorem signs : Nonempty (Signs m) := by
  obtain ⟨a,b,K,hK,he⟩ := signed m
  exact ⟨a,b,K,hK,he⟩

namespace Signs
variable {m} (p : Signs m) {T L : ℝ}

def euclid (t : ℝ) := p.K * (weight p.a t - weight p.b t)
def torus (L t : ℝ) := p.K * (torusWeight p.a L t - torusWeight p.b L t)

theorem euclid_int (ht : 0 < T) : IntervalIntegrable p.euclid volume 0 T :=
  ((weight_int p.a ht).sub (weight_int p.b ht)).const_mul p.K

theorem integral (ht : 0 < T) : (∫ t in (0:ℝ)..T, p.euclid t) = weightPrimitive m T := by
  have hh (t : ℝ) (h : 0 < t) :
      HasDerivAt (weightPrimitive m) (p.euclid t) t := primitive_derivative m p.eq h
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun x hx => hh x hx.1) (p.euclid_int ht) (primitive_zero m)
    (hh T ht).continuousAt.continuousWithinAt.tendsto
  exact hv.trans (sub_zero _)

theorem euclid_close (ht : 1 ≤ T) :
    |triangle p.euclid T-2| ≤ (2*m.radius^2+p.K*(p.a.radius^2+p.b.radius^2))/T := by
  have hp := zero_lt_one.trans_le ht
  have hi (a : UnitTorusMollifier) := (subinterval hp (weight_int a (by positivity))).2
  rw [triangle,p.integral hp,add_sub_right_comm,add_div]
  refine (abs_add_le _ _).trans (add_le_add (primitive_close m hp) ?_)
  have ha := (physical_profile p.a).second ht
  have hb := (physical_profile p.b).second ht
  simp_rw [euclid,mul_assoc p.K,sub_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi p.a) (hi p.b)]
  rw [abs_mul,abs_of_pos p.pos,mul_div_assoc,add_div]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le _ (1-Real.log 2) _).trans
    (add_le_add ha ((abs_sub_comm _ _).trans_le hb))) p.pos.le

theorem torus_close (hL : 0 < L) (ha : p.a.radius ≤ L/2) (hb : p.b.radius ≤ L/2)
    (ht : 1 ≤ T) (hu : 2*T ≤ L^2) :
    |triangle (p.torus L) T-2| ≤ 4*p.K*((imageCost+1)/L^2)*T +
      (2*m.radius^2+p.K*(p.a.radius^2+p.b.radius^2))/T := by
  have hp := zero_lt_one.trans_le ht
  have hj : IntervalIntegrable (p.torus L) volume 0 (2*T) :=
    ((torus_int p.a hL ha (by positivity) hu).sub
      (torus_int p.b hL hb (by positivity) hu)).const_mul p.K
  refine (abs_sub_le _ (triangle p.euclid T) _).trans
    (add_le_add ?_ (p.euclid_close ht))
  rw [show 4*p.K*((imageCost+1)/L^2)*T = 2*(p.K*(((imageCost+1)/L^2) +
    ((imageCost+1)/L^2)))*T by ring]
  refine triangle_compare hp hj (p.euclid_int (by positivity)) ?_
  intro t hh
  rw [torus,euclid,← mul_sub,abs_mul,abs_of_pos p.pos,sub_sub_sub_comm]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    (torus_error p.a hL ha hh.1 (hh.2.trans hu))
    (torus_error p.b hL hb hh.1 (hh.2.trans hu)))) p.pos.le

end Signs

end Critical.TwoLoop.Return
