import Critical.JointOffRecursion

/-! The last physical step may be arbitrarily short. Continue the
comparison mesh to the next full radius for this one step, then
return to the physical radius at a factor of two in the exponent. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open Filter Seed
open scoped Topology
set_option maxHeartbeats 670000

variable {β N τ C c d θ : ℝ} {s : Seed.Setup β}

def ratio (s : Seed.Setup β) := Real.sqrt (1+s.g)

theorem ratio_large (s : Seed.Setup β) : 1 < ratio s :=
  Real.lt_sqrt_of_sq_lt (by linarith only [s.ratio])

theorem ratio_small (s : Seed.Setup β) : ratio s ≤ 2 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [s.small,s.step]⟩

theorem choose_collar (s : Seed.Setup β) :
    ∃ b : ℝ, 4 < b ∧ 0 < 1-2/b ∧ 1 < (1-2/b)*ratio s := by
  let a := ratio s
  have ha : 1 < a := ratio_large _
  let b := 5 + 2*a/(a-1)
  have he : 0 < a-1 := sub_pos.mpr ha
  have hh : 2*a/(a-1) < b := by unfold b; linarith
  have hb : 4 < b := by unfold b; linarith only [show 0 ≤ 2*a/(a-1) by positivity]
  have hb₀ : 0 < b := by linarith
  refine ⟨b,hb,sub_pos.mpr ((div_lt_iff₀ hb₀).mpr (by linarith)),?_⟩
  have hh' := (div_lt_iff₀ he).mp hh
  change 1 < (1-2/b)*a
  field_simp
  rw [lt_div_iff₀ hb₀]
  linarith only [hh']

def radius (r : Seed.Mesh s N τ) (j : ℕ) := Real.sqrt (r.t (j+1))

def fullRadius (r : Seed.Mesh s N τ) (j : ℕ) := ratio s * Real.sqrt (r.t j)

variable (r : Seed.Mesh s N τ)

theorem radius_pos (j : ℕ) : 0 < radius r j := Real.sqrt_pos.mpr (r.pos _)

theorem full_step (j : ℕ) (hj : j+1 < r.k) : radius r j = fullRadius r j := by
  unfold radius fullRadius ratio
  rw [← r.full j hj,Real.sqrt_mul (by have := s.ratio; positivity)]

theorem full_geometric : Geometric (fullRadius r) r.k (ratio s) := by
  refine ⟨ratio_large _,fun j => mul_pos (zero_lt_one.trans (ratio_large _))
    (Real.sqrt_pos.mpr (r.pos j)),?_⟩
  intro j hj
  rw [← full_step r j hj]
  exact le_rfl

theorem radius_bounds (j : ℕ) (hj : j < r.k) :
    radius r j ≤ fullRadius r j ∧ fullRadius r j ≤ 2*radius r j := by
  constructor
  · have hh := Real.sqrt_le_sqrt (r.step _ hj).2
    rw [Real.sqrt_mul (by have := s.ratio; positivity)] at hh
    exact hh
  exact mul_le_mul (ratio_small _) (Real.sqrt_le_sqrt (r.step _ hj).1)
    (Real.sqrt_nonneg _) (by norm_num)

theorem relaxed (hc : 0 < c) (hC : 0 < C) (hd : 0 ≤ d)
    {F : ℕ → ℝ → ℝ} (hF : ∀ i R, 0 ≤ F i R) (hf : Recursion (radius r) r.k θ C c d F) :
    Recursion (fullRadius r) r.k θ C c d F := by
  refine ⟨hf.bounded,?_⟩
  intro j hj R hr
  have hw := (radius_bounds r j hj).1
  have hp := radius_pos r j
  have hf' := full_geometric r |>.pos j
  have hR := (mul_nonneg hd hf'.le).trans hr
  refine (hf.compare j hj R ((mul_le_mul_of_nonneg_left hw hd).trans hr)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hC.le))
  · exact neg_le_neg (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hR hp hw) hc.le)
  intro i hi
  rw [← full_step r i (by have := Finset.mem_range.mp hi; omega)]
  have hh := div_le_div_of_nonneg_right hw (radius_pos r i).le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hp.le
    (radius_pos r i).le) hh 2) (hF _ _)

theorem physical (s : Seed.Setup β) (hc : 0 < c) (hC : 0 < C) (hd : 0 ≤ d)
    (hθ : 1 < θ*ratio s) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N τ : ℝ} (r : Seed.Mesh s N τ) {F : ℕ → ℝ → ℝ},
      (∀ i R, 0 ≤ F i R) → Recursion (radius r) r.k θ C c d F →
      ∀ j < r.k, ∀ R : ℝ, 0 ≤ R → F j R ≤ B*Real.exp (-(c/2*(R/radius r j))) := by
  obtain ⟨B,hB,h⟩ := decay (ratio_large s) hc hθ hC d
  refine ⟨B,hB,?_⟩
  intro N τ r F hF hf j hj R hR

  refine (h (full_geometric r) (relaxed r hc hC hd hF hf) j hj R hR).trans ?_
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply Real.exp_le_exp.mpr
  have hu := div_le_div_of_nonneg_left hR ((full_geometric r).pos j) (radius_bounds r j hj).2
  rw [show R/(2*radius r j) = R/radius r j/2 by ring] at hu
  linarith only [mul_le_mul_of_nonneg_left hu hc.le]

end Critical.Shield.Alarm.OffBall.Collar

