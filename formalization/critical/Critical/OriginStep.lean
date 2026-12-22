import Critical.OriginTerms

/-! Elementary bounds for a variation and its two endpoint values.
The constants are independent of the number of frequencies. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

variable {h x y u v B : ℝ}

structure Step (h x y A : ℝ) : Prop where
  left : |x| ≤ A
  right : |y| ≤ A
  change : |x-y| ≤ |h| * A

namespace Step

theorem pos (p : Step h x y A) : 0 ≤ A := (abs_nonneg _).trans p.left

theorem enlarge (p : Step h x y A) (ha : A ≤ B) : Step h x y B :=
  ⟨p.left.trans ha,p.right.trans ha,p.change.trans (mul_le_mul_of_nonneg_left ha (abs_nonneg _))⟩

theorem add (p : Step h x y A) (q : Step h u v B) :
    Step h (x+u) (y+v) (A+B) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add p.left q.left),
    (abs_add_le _ _).trans (add_le_add p.right q.right),?_⟩
  rw [add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans (add_le_add p.change q.change)

theorem scale (p : Step h x y A) (c : ℝ) :
    Step h (c*x) (c*y) (|c| * A) := by
  refine ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left p.left (abs_nonneg _),
    by rw [abs_mul]; exact mul_le_mul_of_nonneg_left p.right (abs_nonneg _),?_⟩
  rw [← mul_sub,abs_mul,mul_left_comm |h|]
  exact mul_le_mul_of_nonneg_left p.change (abs_nonneg _)

theorem mul (p : Step h x y A) (q : Step h u v B) :
    Step h (x*u) (y*v) (2*A*B) := by
  have he : A*B ≤ 2*A*B := by linarith only [mul_nonneg p.pos q.pos]
  constructor
  · rw [abs_mul]
    exact (mul_le_mul p.left q.left (abs_nonneg _) p.pos).trans he
  · rw [abs_mul]
    exact (mul_le_mul p.right q.right (abs_nonneg _) p.pos).trans he
  rw [show x*u-y*v = (x-y)*u+y*(u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul p.change q.left (abs_nonneg _) (mul_nonneg (abs_nonneg _) p.pos))
    (mul_le_mul p.right q.change (abs_nonneg _) p.pos)).trans_eq (by ring)

theorem affine (hh : |h| ≤ 1) (hx : |x| ≤ A) (hu : |u| ≤ B) :
    Step h (x+h*u) x (A+B) := by
  have ha := (abs_nonneg _).trans hx
  have hb := (abs_nonneg _).trans hu
  refine ⟨(abs_add_le _ _).trans (add_le_add hx ?_),hx.trans (le_add_of_nonneg_right hb),?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans hu
  rw [add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_left (hu.trans (le_add_of_nonneg_left ha)) (abs_nonneg _)

def sixth (q r D X : ℝ) := q * (q^2*D + r^2 + 2*q*r*X)

theorem sixth_step {q q' r r' D D' X X' : ℝ}
    (pq : Step h q q' (2*g^2)) (pr : Step h r r' (B*g^2))
    (pd : Step h D D' (B^2)) (px : Step h X X' B) :
    Step h (sixth q r D X) (sixth q' r' D' X') (136*B^2*g^6) := by
  have he := pq.mul ((((pq.mul pq).mul pd).add (pr.mul pr)).add (((pq.scale 2).mul pr).mul px))
  simp only [abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  unfold sixth
  simp only [sq q,sq q',sq r,sq r']
  exact he.enlarge (le_of_eq (by ring))

end Step

end Critical.Tangent.Origin
