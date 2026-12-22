import Critical.ClockCharacterMain

/-! Uniform stability of the shifted logarithmic heat-cell correction. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000


open Quadrature Return.Difference

variable {G : KineticMatrix} {k : Grid 4} {x : ℝ}



variable {D E : KineticMatrix} {a b d t : ℝ}


variable {y z ρ : ℝ}

theorem even_bound (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |evenSlope x y z| ≤ y+z^2 := by
  apply interval zero_le_one le_rfl (by positivity)
  intro q hq
  have hh : Real.exp (-(q*x/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg hq.1.le hx) zero_le_two))
  rw [evenEntry,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (abs_nonneg _) hh).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_mul ((1-q)*q/8),abs_of_nonneg hy,abs_of_nonneg (sq_nonneg z)]
  refine add_le_add (mul_le_of_le_one_left hy ?_) (mul_le_of_le_one_left (sq_nonneg z) ?_)
  · rw [abs_le]
    constructor <;> linarith only [hq.1,hq.2]
  · have hs := mul_nonneg (sub_nonneg.mpr hq.2) hq.1.le
    rw [abs_le]
    constructor <;> nlinarith only [hs,sq_nonneg q,hq.2]

theorem damp_cube (hx : 0 ≤ x) : Real.exp (-(x/4))*(1+x)^3 ≤ 1728 := by
  have he : 1+x ≤ 12*Real.exp (x/12) := by linarith only [Real.add_one_le_exp (x/12)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 3)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,mul_left_comm,← Real.exp_nat_mul,← Real.exp_add,
    show -(x/4)+(↑(3:ℕ):ℝ)*(x/12) = 0 by norm_num; ring,Real.exp_zero]
  norm_num

theorem shift_bound (hx : 0 ≤ x) (hρ : 0 < ρ) (hr : ρ ≤ 1) (ht : t = ρ^2)
    (hy : 0 ≤ y) (hu : y ≤ 192*t) (hz : |z| ≤ ρ*(x+192))
    (h₁ : 0 ≤ x+(y+z)) (h₂ : 0 ≤ x+(y-z)) :
    Real.exp (-(x/4))*|2*(1-cutoff y)+3*shiftedJ x y z| ≤ 1500000000000*t := by
  have hp : 0 < t := by rw [ht]; positivity
  have hev := even_bound (z:=z) hx hy
  have h₀ := log_shift hx hy h₁ h₂
  have hd := shift_price hx hρ hr ht hy hu hz
  have h₃ : |shiftedJ x y z| ≤ y^2+(y+|z|)^3 + (y+z^2) := by
    linarith only [abs_sub_abs_le_abs_sub (shiftedJ x y z) (evenSlope x y z),h₀,hev]
  have h₄ : z^2 ≤ 36864*t*(1+x)^3 := by
    have hh := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs,mul_pow,← ht] at hh
    have hi := pow_le_pow_left₀ (show 0 ≤ x+192 by positivity)
      (show x+192 ≤ 192*(1+x) by linarith only [hx]) 2
    rw [mul_pow] at hi
    have hl := pow_le_pow_right₀ (show 1 ≤ 1+x by linarith only [hx]) (by decide : 2 ≤ 3)
    linarith only [hh,mul_le_mul_of_nonneg_left hi hp.le,mul_le_mul_of_nonneg_left hl hp.le]
  have h₅ : |2*(1-cutoff y)+3*shiftedJ x y z| ≤ 800000000*t*(1+x)^3 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have hi := mul_le_mul_of_nonneg_left hr (show 0 ≤ t*(1+x)^3 by positivity)
    have hl := le_mul_of_one_le_right hp.le
      (one_le_pow₀ (le_add_of_nonneg_right hx) (n:=3))
    linarith only [h₃,h₄,hd,hi,hl,hu,(cutoff_error hy).2,sq_nonneg y,
      mul_nonneg hp.le hy,show 0 ≤ (y+|z|)^3 by positivity,hp]
  refine (mul_le_mul_of_nonneg_left h₅ (Real.exp_pos _).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (damp_cube hx) hp.le,hp]

def angleTerm (G D : KineticMatrix) (t b : ℝ) (k m : Grid 4) :=
  Stable.damp G k t * jet G D (radiusTime t) b m k

theorem angle_change (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (hd : 0 ≤ d) (h : ∀ i j, |D i j-E i j| ≤ d) (hm : |a-b| ≤ d)
    (k : Grid 4) (t : ℝ) (ht : radiusTime t ≤ 1) (i j : Fin 4) :
    |angleTerm G D t a k (direction i j) - angleTerm G E t b k (direction i j)| ≤
      2000000000000*d := by
  let m := direction i j
  let s := radiusTime t
  let X := arg G s k
  let Y := arg G s m
  let Z := cross G s m k
  let W := Stable.damp G k t
  have hx : 0 ≤ X := arg_nonneg hG (Mass.pos t) _
  have hy : 0 ≤ Y := arg_nonneg hG (Mass.pos t) _
  have hp : 0 < s := Mass.pos t
  have hr : Real.exp t ≤ 1 := by
    unfold radiusTime at ht
    nlinarith only [ht]
  have hw : 0 ≤ W := (Real.exp_pos _).le
  have hw' : W ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hx (by norm_num)))
  obtain ⟨_,hu,_⟩ := axisMatrix_bounds hG (direction_bound i j)
  have h₁ := arg_nonneg hG hp (k+m)
  have h₂ := arg_nonneg hG hp (k-m)
  rw [arg_add hs] at h₁
  rw [arg_sub hs] at h₂
  have hz : W * |2*(1-cutoff Y)+3*shiftedJ X Y Z| ≤ 1500000000000*s :=
    shift_bound hx (Real.exp_pos t) hr rfl hy
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu hp.le)
      ((cross_bound hG hs (Real.exp_pos t) (show s = (Real.exp t)^2 from rfl) m k).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (Real.exp_pos _).le)) h₁ h₂
  have ha : |(a-b)*κ| ≤ d := by
    rw [abs_mul,abs_of_pos κ_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) κ_le).trans hm
  have he : |axisValue D m-axisValue E m| ≤ 1536*d :=
    (axis_change hG hd h m).trans (by linarith only [mul_le_mul_of_nonneg_left hu hd])
  simp only [angleTerm,jet,difference hs]
  rw [← mul_sub,← sub_div]
  change |W * ((correction X Y Z s a (axisValue D m)-correction X Y Z s b (axisValue E m))/s)| ≤ _
  rw [← mul_div_assoc,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [show W * (correction X Y Z s a (axisValue D m)-correction X Y Z s b (axisValue E m)) =
      (a-b)*κ*(W*(2*(1-cutoff Y)+3*shiftedJ X Y Z)) -
        2*s*(axisValue D m-axisValue E m)*(W*cutoff Y) by unfold correction; ring]
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg hw,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hκ : |a-b| * |κ| ≤ d := by rw [← abs_mul]; exact ha
  have hh := mul_le_mul hκ hz (mul_nonneg hw (abs_nonneg _)) hd
  have hl := mul_le_mul (mul_le_mul_of_nonneg_left he (show 0 ≤ 2*s by positivity))
    (mul_le_one₀ hw' (abs_nonneg _) (cutoff_bound hy)) (by positivity) (by positivity)
  linarith only [hh,hl,mul_nonneg hd hp.le]

end Critical.TwoLoop.Physical.Character
