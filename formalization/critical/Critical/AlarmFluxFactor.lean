import Critical.AlarmMassArc
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Integrating factor for the marked equation on a stopped prefix.
The clock starts at log-radius a with remaining length D. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open Set MeasureTheory
set_option maxHeartbeats 480000

def factor (D a x : ℝ) : ℝ :=
  (D - (x-a)) ^ (1/4:ℝ) / D ^ (1/4:ℝ)

variable {D a b c x : ℝ}

theorem factor_one (hD : 0 < D) : factor D a a = 1 := by
  rw [factor,sub_self,sub_zero,div_self (Real.rpow_pos_of_pos hD _).ne']

theorem factor_le (hx : a ≤ x) (h : 0 < D-(x-a)) : |factor D a x| ≤ 1 := by
  have hh : 0 < D := by linarith
  rw [factor,abs_of_pos (by positivity),div_le_one (by positivity)]
  exact Real.rpow_le_rpow h.le (by linarith) (by norm_num)

theorem factor_deriv (h : 0 < D-(x-a)) :
    HasDerivAt (factor D a) (-(factor D a x)/(4*(D-(x-a)))) x := by
  have hd : HasDerivAt (fun y => D - (y-a)) (-1) x :=
    ((hasDerivAt_id' x).sub_const a).const_sub D
  have hh := (hd.rpow_const (p := (1/4:ℝ)) (.inl h.ne')).div_const (D^(1/4:ℝ))
  convert hh using 1
  dsimp only [factor]
  rw [Real.rpow_sub_one h.ne',← div_div]
  ring

theorem weighted_arc (F G : ℝ → ℝ) (ha : a ≤ b) (hb : b ≤ c) (hD : 0 < D-(c-a))
    (hf : ContinuousOn F (Icc b c)) (hg : ContinuousOn G (Icc b c))
    (hd : ∀ t ∈ Ioo b c, HasDerivAt F (G t) t) :
    |factor D a c * F c - factor D a b * F b| ≤
      ∫ x in b..c, |G x - F x / (4*(D-(x-a)))| := by
  let E := fun x => G x - F x / (4*(D-(x-a)))
  have hp (x : ℝ) (hx : x ∈ Icc b c) : 0 < D - (x-a) := by linarith only [hx.2,hD]
  have hw : ContinuousOn (factor D a) (Icc b c) :=
    fun x hx => (factor_deriv (hp x hx)).continuousAt.continuousWithinAt
  have he : ContinuousOn E (Icc b c) :=
    hg.sub (hf.div (by fun_prop) (fun x hx => (mul_pos (by norm_num : (0:ℝ)<4) (hp x hx)).ne'))
  have hder (x : ℝ) (hx : x ∈ Ioo b c) :
      HasDerivAt (fun t => factor D a t * F t) (factor D a x * E x) x := by
    convert (factor_deriv (hp x (Ioo_subset_Icc_self hx))).mul (hd x hx) using 1
    unfold E
    ring
  have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb (hw.mul hf) hder
    ((hw.mul he).intervalIntegrable_of_Icc (μ := volume) hb)
  rw [← hu]
  refine (intervalIntegral.abs_integral_le_integral_abs hb).trans
    (intervalIntegral.integral_mono_on hb ((hw.mul he).abs.intervalIntegrable_of_Icc hb)
      (he.abs.intervalIntegrable_of_Icc hb) ?_)
  intro x hx
  change |factor D a x * E x| ≤ |E x|
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (factor_le (ha.trans hx.1) (hp x hx))

theorem telescope (t : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (n : ℕ) (hD : 0 < D) (ht : ∀ j ≤ n, t 0 ≤ t j)
    (hp : ∀ j < n, 0 < D-(t (j+1)-t 0))
    (ha : ∀ j ≤ n,
      |factor D (t 0) (t (j+1)) * F j (t (j+1)) - factor D (t 0) (t j) * F j (t j)| ≤ ε j) :
    |factor D (t 0) (t (n+1)) * F n (t (n+1)) - F 0 (t 0)| ≤
      (∑ j ∈ Finset.range (n+1), ε j) +
      (∑ j ∈ Finset.range n, |F (j+1) (t (j+1)) - F j (t (j+1))|) := by
  induction n with
  | zero =>
    have h := ha 0 le_rfl
    rw [factor_one hD,one_mul] at h
    simpa using h
  | succ n ih =>
    let f := factor D (t 0) (t (n+1))
    have hj : |f * F (n+1) (t (n+1)) - f * F n (t (n+1))| ≤
        |F (n+1) (t (n+1)) - F n (t (n+1))| := by
      rw [← mul_sub,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (factor_le (ht (n+1) le_rfl) (hp n (Nat.lt_succ_self _)))
    have hh := ih (fun j hj => ht j (Nat.le_succ_of_le hj))
      (fun j hj => hp j (Nat.lt_succ_of_lt hj)) (fun j hj => ha j (Nat.le_succ_of_le hj))
    refine (abs_sub_le _ (f * F (n+1) (t (n+1))) _).trans
      ((add_le_add (ha _ le_rfl)
        ((abs_sub_le _ (f * F n (t (n+1))) _).trans (add_le_add hj hh))).trans_eq ?_)
    rw [Finset.sum_range_succ _ (n+1),Finset.sum_range_succ (fun j => |F (j+1) (t (j+1)) - F j (t (j+1))|)]
    ring

end Critical.Shield.Alarm.OffBall.Source.Mark

