import Critical.ContactRadius

/-! The two faces of an insertion are distinct points.  The last
post-insertion face is represented by a one-point interval. -/
noncomputable section
namespace Critical.Seed.Mesh
open Set Shield Shield.Method RealAxis.HeatSymbol

variable {β N τ : ℝ} {a : Setup β} (r : Mesh a N τ)

def logPoint (j : ℕ) := Real.log (Real.sqrt (r.t (min j r.k)))
def arc (j : ℕ) := Icc (r.logPoint j) (r.logPoint (j+1))

theorem logPoint_time (j : ℕ) :
    time (-r.logPoint j) = r.t (min j r.k) := by
  rw [time,neg_neg,logPoint,Real.exp_log (Real.sqrt_pos.mpr (r.pos _)),
    Real.sq_sqrt (r.pos _).le]

theorem logPoint_mono : Monotone r.logPoint := by
  intro i j hij
  exact Real.log_le_log (Real.sqrt_pos.mpr (r.pos _))
    (Real.sqrt_le_sqrt (r.increasing (min_le_min hij le_rfl) (min_le_right _ _)))

theorem last_arc : r.arc r.k = {r.logPoint r.k} := by
  have he : r.logPoint (r.k+1) = r.logPoint r.k := by
    rw [logPoint,logPoint,min_eq_right (Nat.le_succ _),min_self]
  rw [arc,he,Icc_self]

theorem arc_right (j : ℕ) : r.logPoint (j+1) ∈ r.arc j :=
  right_mem_Icc.mpr (r.logPoint_mono (Nat.le_succ _))

theorem arc_left (j : ℕ) : r.logPoint j ∈ r.arc j :=
  left_mem_Icc.mpr (r.logPoint_mono (Nat.le_succ _))

private theorem time_mono {x y : ℝ} (h : x ≤ y) : time (-x) ≤ time (-y) := by
  rw [time,time,neg_neg,neg_neg]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h) _

def onArc {j : ℕ} (hj : j ≤ r.k) {x : ℝ} (hx : x ∈ r.arc j) : SectionAt r where
  k := j
  stop := hj
  s := -x
  before := by
    have hh := time_mono hx.1
    rwa [r.logPoint_time,min_eq_left hj] at hh
  after := by
    have hh := time_mono hx.2
    rw [r.logPoint_time] at hh
    apply hh.trans
    have hd := a.pos
    rcases hj.eq_or_lt with he|hl
    · rw [min_eq_right (by omega : r.k ≤ j+1),he]
      exact le_mul_of_one_le_left (r.pos _).le (by linarith)
    · rw [min_eq_left hl]
      exact (r.step j hl).2.trans (mul_le_mul_of_nonneg_right
        (add_le_add_left a.step _) (r.pos _).le)
  short := by
    have hh := time_mono hx.2
    rw [r.logPoint_time] at hh
    exact hh.trans (r.last _ (min_le_right _ _))

end Critical.Seed.Mesh
