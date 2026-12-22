import Critical.ClockProfileArc

/-! A change of scheme is charged using the unnormalised variance and
kinetic projection on the two sides. No bound on a jump in clock
coordinates is required. -/
noncomputable section
namespace Critical.TwoLoop.Profile
set_option maxHeartbeats 370000
open Set

variable {i C N K l r ω a d : ℝ}

structure Reading (C N : ℝ) where
  B : ℝ
  T : ℝ
  pos : 0 < B
  bound : B ≤ C/N
  trace : |T| ≤ C*B
  inv : 1/B ≤ C*N

namespace Reading

variable (x y : Reading C N)

def clock (i : ℝ) := X i x.B (x.T/x.B)
def fee (i : ℝ) := ((C*N)^2*|x.B-y.B|+C*N*|x.T-y.T|)/(4*i)

theorem formula (hi : 0 < i) : x.clock i = (1+2*x.T)/(8*i*x.B) := by
  have hb := x.pos
  rw [clock,eq_div_iff (by positivity : 8*i*x.B ≠ 0),mul_comm,X_mul hi hb]
  field_simp
  ring

theorem large (h : Control i C N K) : 1 ≤ x.clock i := by
  apply h.clock x.pos x.bound
  rw [abs_div,abs_of_pos x.pos,div_le_iff₀ x.pos]
  exact x.trace

theorem fee_bound (h : Control i C N K) : |x.clock i - y.clock i| ≤ x.fee y i := by
  have hi := h.positive
  have hx := x.pos
  have hy := y.pos
  have hc : 0 < C := zero_lt_one.trans_le h.unit
  have hn : 1 ≤ N := by nlinarith only [h.large,h.unit]
  have ht : |1+2*y.T| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp y.trace,h.shrink y.bound]
  have h₀ : |1/x.B - 1/y.B| ≤ (C*N)^2 * |x.B-y.B| := by
    rw [show 1/x.B-1/y.B=1/x.B*(1/y.B)*(y.B-x.B) by field_simp,
      abs_mul,abs_of_pos (by positivity : 0 < 1/x.B*(1/y.B)),abs_sub_comm y.B,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul x.inv y.inv (by positivity)
      (by positivity)) (abs_nonneg _)
  have h₁ : |2*(1/x.B)*(x.T-y.T)| ≤ 2*(C*N) * |x.T-y.T| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*(1/x.B))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      x.inv (by norm_num)) (abs_nonneg _)
  have h₂ : |(1+2*y.T)*(1/x.B-1/y.B)| ≤ 2*((C*N)^2 * |x.B-y.B|) := by
    rw [abs_mul]
    exact mul_le_mul ht h₀ (abs_nonneg _) (by norm_num)
  have h₃ : x.clock i - y.clock i =
      (2*(1/x.B)*(x.T-y.T) + (1+2*y.T)*(1/x.B-1/y.B))/(8*i) := by
    rw [x.formula hi,y.formula hi]
    field_simp
    ring
  rw [h₃,abs_div,abs_of_pos (by positivity : 0 < 8*i),div_le_iff₀ (by positivity : 0 < 8*i)]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  unfold fee
  exact le_of_eq (by field_simp; ring)

end Reading

def Branch.read (p : Branch i C N l r ω a d) (t : ℝ) (ht : t ∈ Icc a d)
    (hi : 1/p.B t ≤ C*N) : Reading C N :=
  ⟨p.B t,p.T t,p.pos t ht,p.bound t ht,p.trace t ht,hi⟩

def toll {x y e : ℝ} (h : |y-x| ≤ e) : Run.Insertions x y where
  n := 1
  z j := if j = 0 then x else y
  start := rfl
  stop := rfl
  e _ := e
  step j hj := by
    have : j = 0 := by omega
    subst j
    exact h

theorem toll_cost {x y e : ℝ} (h : |y-x| ≤ e) : (toll h).cost = e := by
  simp [Run.Insertions.cost,toll]

end Critical.TwoLoop.Profile
