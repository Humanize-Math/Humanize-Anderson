import Critical.ClockCharacterDiff

/-! Uniform control of the deconvolution factor after screened Gaussian damping. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000


open Quadrature Return.Difference

variable {G : KineticMatrix} {k : Grid 4} {x : ℝ}

theorem lip_sq (k : Grid 4) :
    (torusOperatorModeLipschitzConstant k : ℝ)^2 ≤ 4*squareSum (periodicFrequency 1 k) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 4 => (1:ℝ))
    (fun i => |periodicFrequency 1 k i|)
  simpa [torusOperatorModeLipschitzConstant,squareSum,periodicFrequency,gridPoint,abs_mul,
    abs_of_pos Real.pi_pos,sq_abs,mul_pow] using hh

theorem read_bound (hG : matrixCube G (1/8)) (k : Grid 4) (x : ℝ) :
    Stable.damp G k x * Real.exp (Projection.rate k*radiusTime x) ≤ 1 := by
  rw [Stable.damp,← Real.exp_add,Real.exp_le_one_iff,Projection.rate,arg]
  linarith only [mul_le_mul_of_nonneg_left (hG.elliptic (periodicFrequency 1 k)).1 (Mass.pos x).le]

theorem read_norm (k : Grid 4) (x : ℝ) (p : Pair) :
    ‖Projection.read x k p‖ = Real.exp (Projection.rate k*radiusTime x) := by
  simp only [Projection.read,Projection.wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Complex.norm_conj,norm_unitTorusOperatorModeFn,mul_one]

theorem damp_test (hG : matrixCube G (1/8)) (k : Grid 4) (x : ℝ) (p : Pair) :
    Stable.damp G k x * ‖Projection.test x k p‖ ≤
      4*axisValue G k*(radiusTime x+dist p.1 p.2^2) := by
  let t := Projection.rate k*radiusTime x
  let u := Real.exp t
  have he : Projection.test x k p = ((1-u*(Projection.wave k p).re:ℝ):ℂ) := by
    rw [Projection.test,Projection.read_zero,Projection.read_neg,Complex.add_conj]
    simp only [Projection.read,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat,u,t]
    ring
  have hd : 0 ≤ Stable.damp G k x := (Real.exp_pos _).le
  have hx := Mass.pos x
  have ht := mul_nonneg (Projection.rate_pos k) hx.le
  have hi : |u-1| ≤ u*t := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
    unfold u
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht))]
    linarith only [hh]
  have hh : |1-u*(Projection.wave k p).re| ≤ |u-1| + u*|(Projection.wave k p).re-1| := by
    have := abs_sub_le 1 u (u*(Projection.wave k p).re)
    rw [abs_sub_comm 1 u,abs_sub_comm u (u*_),
      show u*(Projection.wave k p).re-u = u*((Projection.wave k p).re-1) by ring,abs_mul,
      abs_of_pos (show 0 < u from Real.exp_pos _)] at this
    exact this
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  have hu := hh.trans (add_le_add hi
    (mul_le_mul_of_nonneg_left (Projection.wave_cos k p) (show 0 ≤ u from (Real.exp_pos _).le)))
  rw [← mul_add] at hu
  refine (mul_le_mul_of_nonneg_left hu hd).trans ?_
  rw [← mul_assoc]
  refine (mul_le_of_le_one_left (by positivity) (read_bound hG k x)).trans ?_
  unfold t Projection.rate axisValue
  have hb := (hG.elliptic (periodicFrequency 1 k)).1
  linarith only [mul_le_mul_of_nonneg_right hb hx.le,mul_le_mul_of_nonneg_right hb
    (sq_nonneg (dist p.1 p.2)),mul_le_mul_of_nonneg_right (lip_sq k)
    (sq_nonneg (dist p.1 p.2)),mul_nonneg (squareSum_nonneg (periodicFrequency 1 k)) hx.le]

def allowance := 4 + ∑ i : Fin 4, ∑ j : Fin 4, Projection.allowance (direction i j)

theorem low (i j : Fin 4) : Projection.allowance (direction i j) ≤ allowance := by
  have hp (i j) := Projection.allowance_nonneg (direction i j)
  exact (Finset.single_le_sum (s := Finset.univ) (f := fun j => Projection.allowance (direction i j))
    (fun _ _ => hp _ _) (Finset.mem_univ j)).trans ((Finset.single_le_sum
      (s := Finset.univ) (f := fun i => ∑ j : Fin 4, Projection.allowance (direction i j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => hp _ _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (by norm_num)))

theorem allowance_lo : 4 ≤ allowance :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Projection.allowance_nonneg _)

theorem triple_bound (hG : matrixCube G (1/8)) (k : Grid 4) (x : ℝ) (z : Ends (Fin 3)) :
    gauss G (radiusTime x) (1/2) k * ‖test x (triple k) z‖ ≤ 1 := by
  rw [triple_read,read_norm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (read_bound hG k x)
  rw [Stable.damp,gauss,Real.exp_le_exp]
  linarith only [arg_nonneg hG (Mass.pos x) k]

end Critical.TwoLoop.Physical.Character
