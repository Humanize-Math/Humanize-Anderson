import Critical.SeedLocal

/-! Payment of a sixteenth power at a rare cell. The probability
has exponent at least 12/5 in units of minus the log radius, leaving
a strict gain after the inverse heat time has been paid. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 420000
local notation "ν" => (volume : Measure UnitTorus)

variable {β N M L B x t τ : ℝ} {s : Setup β} {i : Cutoff}

def depth (t : ℝ) := -Real.log (Real.sqrt t)

def price (t : ℝ) := Real.exp (-(12/5)*depth t)

theorem depth_time (ht : 0 < t) : t = Real.exp (-2*depth t) := by
  rw [depth,Real.log_sqrt ht.le,show (-2:ℝ)* -(Real.log t/2) = Real.log t by ring,
    Real.exp_log ht]

theorem depth_range (r : Mesh s N τ) (hτ : Real.exp (-6*N) ≤ τ)
    {j : ℕ} (hj : j ≤ r.k) :
    β*N ≤ depth (r.t j) ∧ depth (r.t j) ≤ 3*N := by
  have hh := r.last _ hj
  have hl := hτ.trans (r.first j hj)
  rw [depth_time (r.pos j),Real.exp_le_exp] at hh hl
  constructor <;> linarith

theorem price_at (r : Mesh s N (micro L B i)) (j : ℕ) (hj : j < r.k)
    (hl : 0 ≤ L) (hb : 0 < B) (hi : i.length ≤ 2*N)
    (ht : 1 + Real.log (8*(L+B+1))/2 ≤ β*N/20) (hx : |x| ≤ 2*β/1000) :
    deviation i x (micro L B i) (r.t (j+1)) ≤ price (r.t (j+1)) := by
  have ha := r.last _ hj
  rw [depth_time (r.pos _),Real.exp_le_exp] at ha
  have hh := location (i := i) (r.pos (j+1)) hl hb ht
  rw [one_div,Real.log_inv,← depth] at hh
  have h₀ := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 i.length_pos.le
  have h₁ := mul_le_mul_of_nonneg_left hi s.beta.le
  have h₂ := mul_pos s.beta i.length_pos
  rw [deviation,price,Real.exp_le_exp]
  linarith only [hh,ha,h₀,h₁,h₂]

def threshold (t : ℝ) := Real.exp (depth t/3)
def power (β M : ℝ) := Real.exp (β*M/8)
def miss (M : ℝ) := Real.exp (-8*M)
def loss (β M C : ℝ) := (4+C^2)*Real.exp (-(β*M)/30)

theorem price_bound (ht : 0 < t) (hβ : 0 < β) (hb : β ≤ 1) (hm : 0 < M)
    (hl : β*M/2 ≤ depth t) (hu : depth t ≤ 3*M) (C : ℝ) :
    2*threshold t*price t + 2*(power β M/threshold t^7) + C^2*miss M ≤ t*loss β M C := by
  let c := Real.exp (-(β*M)/30)
  have he : threshold t*price t ≤ t*c := by
    conv_rhs => lhs; rw [depth_time ht]
    unfold threshold price c
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [hl,mul_pos hβ hm]
  have hk : power β M/threshold t^7 ≤ t*c := by
    conv_rhs => lhs; rw [depth_time ht]
    unfold power threshold c
    rw [← Real.exp_nat_mul,← Real.exp_sub,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [hl,mul_pos hβ hm]
  have hd : miss M ≤ t*c := by
    conv_rhs => lhs; rw [depth_time ht]
    unfold miss c
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hu,hm,mul_le_of_le_one_left hm.le hb]
  rw [mul_assoc]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)))
    (mul_le_mul_of_nonneg_left hd (sq_nonneg _))).trans_eq ?_
  unfold loss c
  ring

end Critical.Shield.Reset
