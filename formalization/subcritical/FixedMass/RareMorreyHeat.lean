import FixedMass.RareEuclideanHeat
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The local L² mass bound implies the manuscript's pointwise
heat-smoothing estimate in dimension four. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem rare_norm_sq_le_squareSum (x : Coordinates 4) : ‖x‖ ^ 2 ≤ squareSum x := by
  have hnorm : ‖x‖ ≤ Real.sqrt (squareSum x) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have h := Finset.single_le_sum (f := fun j : Fin 4 => (x j)^2) (fun j _ => sq_nonneg (x j))
      (Finset.mem_univ i)
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, squareSum] using Real.sqrt_le_sqrt h
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt (squareSum_nonneg _))

private def rareMorreyAnnulus (x : Coordinates 4) (r : ℝ) (n : ℕ) : Set (Coordinates 4) :=
  {y | dist y x ∈ Ico ((n : ℝ)*r) (((n : ℝ)+1)*r)}

private theorem rareMorreyAnnulus_measurable (x : Coordinates 4) (r : ℝ) (n : ℕ) :
    MeasurableSet (rareMorreyAnnulus x r n) :=
  measurableSet_Ico.preimage (continuous_id.dist continuous_const).measurable

private theorem rareMorreyAnnulus_disjoint (x : Coordinates 4) {r : ℝ} (hr : 0 < r) :
    Pairwise (Disjoint on rareMorreyAnnulus x r) := by
  have h : ∀ {i j : ℕ}, i < j → Disjoint (rareMorreyAnnulus x r i) (rareMorreyAnnulus x r j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    have hi' : dist y x < ((i : ℝ)+1)*r := hi.2
    have hj' : (j : ℝ)*r ≤ dist y x := hj.1
    have hij' : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hij' hr.le).trans hj')) hi'
  intro i j hij
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact h h'
  · exact (h h').symm

private theorem iUnion_rareMorreyAnnulus (x : Coordinates 4) {r : ℝ} (hr : 0 < r) :
    (⋃ n : ℕ, rareMorreyAnnulus x r n) = univ := by
  apply eq_univ_iff_forall.mpr
  intro y
  let d := dist y x / r
  let n := ⌊d⌋₊
  have hd : 0 ≤ d := div_nonneg dist_nonneg hr.le
  exact mem_iUnion.mpr ⟨n,(le_div_iff₀ hr).mp (Nat.floor_le hd),
    (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one d)⟩

private def rareMorreyGaussianWeight (n : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) ^ 2) / 4) * ((n : ℝ)+1) ^ (2 : ℕ)

private theorem rareMorreyGaussianWeight_nonneg (n : ℕ) : 0 ≤ rareMorreyGaussianWeight n := by
  unfold rareMorreyGaussianWeight
  positivity

private theorem rareMorreyGaussianWeight_summable : Summable rareMorreyGaussianWeight := by
  have hBase := (Real.summable_pow_mul_exp_neg_nat_mul 2 (r := 1/4) (by norm_num)).comp_injective
    Nat.succ_injective
  have hMajor : Summable (fun n : ℕ => Real.exp (1/4) *
      (((n : ℝ)+1)^ (2 : ℕ) * Real.exp (-((n : ℝ)+1)*(1/4)))) := by
    simpa only [Function.comp_def,Nat.cast_succ,neg_mul,mul_comm (1/4 : ℝ)] using hBase.mul_left (Real.exp (1/4))
  apply Summable.of_nonneg_of_le rareMorreyGaussianWeight_nonneg ?_ hMajor
  intro n
  rw [rareMorreyGaussianWeight,mul_left_comm,← Real.exp_add,mul_comm _ (((n : ℝ)+1) ^ (2 : ℕ))]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have h : (n : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) n
  nlinarith only [h]

private theorem rareEuclideanHeat_annulus_bound (x : Coordinates 4) {r : ℝ} (hr : 0 < r)
    (n : ℕ) {y : Coordinates 4} (hy : y ∈ rareMorreyAnnulus x r n) :
    euclideanHeat4 (r^2) (x-y) ≤ (((4*Real.pi)^2)⁻¹ / r^4) * Real.exp (-((n : ℝ)^2)/4) := by
  have hdist : (n : ℝ)*r ≤ ‖x-y‖ := by
    have h : (n : ℝ)*r ≤ dist y x := hy.1
    rw [dist_comm,dist_eq_norm] at h
    exact h
  have hSq := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hr.le) hdist 2).trans
    (rare_norm_sq_le_squareSum (x-y))
  have hExp : -squareSum (x-y) / (4*r^2) ≤ -((n : ℝ)^2)/4 := by
    apply (div_le_iff₀ (show 0 < 4*r^2 by positivity)).2
    rw [mul_pow] at hSq
    nlinarith only [hSq]
  unfold euclideanHeat4
  rw [show ((4*Real.pi*r^2)^2)⁻¹ = ((4*Real.pi)^2)⁻¹ / r^4 by
    rw [mul_pow,← pow_mul,mul_inv,div_eq_mul_inv]]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)

theorem rareEuclideanHeat_integrable_sq_row (u : EuclideanRealL2) {t : ℝ} (ht : 0 < t)
    (x : Coordinates 4) : Integrable (fun y : Coordinates 4 => euclideanHeat4 t (x-y) * u y ^ (2 : ℕ)) := by
  refine ((rareEuclideanL2_integrable_sq u).const_mul (((4*Real.pi*t)^2)⁻¹)).mono'
    (((euclideanHeat4_measurable t).comp (measurable_const.sub measurable_id)).mul
      ((Lp.stronglyMeasurable u).measurable.pow_const 2)).aestronglyMeasurable (.of_forall fun y => ?_)
  change ‖euclideanHeat4 t (x-y) * u y ^ (2 : ℕ)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (euclideanHeat4_nonneg _ _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (rareEuclideanHeat_bound ht.le (x-y)) (sq_nonneg _)

theorem rareEuclideanHeat_rowJensen {t : ℝ} (ht : 0 < t) (u : EuclideanRealL2) (x : Coordinates 4) :
    rareEuclideanHeatFn t u x ^ (2 : ℕ) ≤ ∫ y, euclideanHeat4 t (x-y) * u y ^ (2 : ℕ) := by
  let k (y : Coordinates 4) := euclideanHeat4 t (x-y)
  have hk : Measurable k := (euclideanHeat4_measurable t).comp (measurable_const.sub measurable_id)
  have hK : Integrable k := (euclideanHeat4_integrable ht).comp_sub_left x
  have hM : (∫ y, k y) ≤ 1 :=
    le_of_eq ((integral_sub_left_eq_self (euclideanHeat4 t) volume x).trans (euclideanHeat4_integral ht))
  exact (integral_sq_apply_kernel_row_le hk (Lp.stronglyMeasurable u).measurable
    (fun y => euclideanHeat4_nonneg t (x-y)) hK (rareEuclideanHeat_integrable_sq_row u ht x) hM).2

/-- For a function with squared local mass at most (M d^{2omega}),
heat at time (r^2) has pointwise size at most (C sqrt M, r^{omega-2}). -/
theorem exists_rareEuclideanHeat_pointwise_of_morrey :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanRealL2) {ω M : ℝ}, 0 ≤ ω → ω ≤ 1 → 0 ≤ M →
      (∀ (x : Coordinates 4) {d : ℝ}, 0 < d →
        (∫ y in Metric.closedBall x d, u y ^ (2 : ℕ)) ≤ M * d ^ (2*ω)) →
      ∀ (x : Coordinates 4) {r : ℝ}, 0 < r →
        ‖rareEuclideanHeatFn (r^2) u x‖ ≤ Real.sqrt (C*M) * (r ^ ω / r^2) := by
  let S := ∑' n, rareMorreyGaussianWeight n
  let C := ((4*Real.pi)^2)⁻¹ * S
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (tsum_nonneg rareMorreyGaussianWeight_nonneg)
  refine ⟨C,hC,fun u ω M _hω hω' hM hMor x r hr => ?_⟩
  let k (y : Coordinates 4) := euclideanHeat4 (r^2) (x-y)
  let A := rareMorreyAnnulus x r
  let g (y : Coordinates 4) := k y * u y ^ (2 : ℕ)
  have hg : Integrable g := rareEuclideanHeat_integrable_sq_row u (sq_pos_of_pos hr) x
  let D := ((4*Real.pi)^2)⁻¹ * (M * r ^ (2*ω) / r^4)
  have hI (n : ℕ) :
      (∫ y in A n, g y) ≤ D * rareMorreyGaussianWeight n := by
    let a : ℝ := (n : ℝ)+1
    let B := Metric.closedBall x (a*r)
    have ha : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have har : 0 < a*r := mul_pos (zero_lt_one.trans_le ha) hr
    have hAB : A n ⊆ B := fun y hy => Metric.mem_closedBall.mpr hy.2.le
    let Q := (((4*Real.pi)^2)⁻¹ / r^4) * Real.exp (-((n : ℝ)^2)/4)
    have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
    have hInt := (rareEuclideanL2_integrable_sq u).const_mul Q
    refine (setIntegral_mono_on hg.restrict hInt.restrict (rareMorreyAnnulus_measurable x r n)
      (fun y hy => mul_le_mul_of_nonneg_right (rareEuclideanHeat_annulus_bound x hr n hy) (sq_nonneg _))).trans ?_
    rw [integral_const_mul]
    have hSq : (∫ y in A n, u y ^ (2 : ℕ)) ≤ M*(a*r) ^ (2*ω) :=
      (integral_mono_measure (Measure.restrict_mono hAB le_rfl) (.of_forall fun _ => sq_nonneg _)
        (rareEuclideanL2_integrable_sq u).restrict).trans (hMor x har)
    have hPow : (a*r) ^ (2*ω) ≤ a ^ (2 : ℕ) * r ^ (2*ω) := by
      rw [Real.mul_rpow (zero_le_one.trans ha) hr.le]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num; linarith only [hω'])
    calc
      _ ≤ Q * (M*(a*r) ^ (2*ω)) := mul_le_mul_of_nonneg_left hSq hQ
      _ ≤ Q * (M*(a^ (2 : ℕ)*r ^ (2*ω))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow hM) hQ
      _ = _ := by dsimp only [Q,a,D,rareMorreyGaussianWeight]; ring
  have hUnion : (⋃ n, A n) = univ := iUnion_rareMorreyAnnulus x hr
  have hS := hasSum_integral_iUnion (fun n => rareMorreyAnnulus_measurable x r n)
    (rareMorreyAnnulus_disjoint x hr) (show IntegrableOn g (⋃ n, A n) volume from hg.restrict)
  have hInt : (∫ y, g y) ≤ D * S := by
    have h := hS.summable.tsum_le_tsum hI (rareMorreyGaussianWeight_summable.mul_left D)
    rw [hS.tsum_eq,tsum_mul_left,hUnion,setIntegral_univ] at h
    exact h
  have hJ := rareEuclideanHeat_rowJensen (sq_pos_of_pos hr) u x
  have hSq : ‖rareEuclideanHeatFn (r^2) u x‖ ^ (2 : ℕ) ≤ C*M*(r ^ (2*ω) / r^4) := by
    rw [Real.norm_eq_abs,sq_abs]
    refine hJ.trans (hInt.trans_eq ?_)
    dsimp only [D,C]
    ring
  have hPow : r ^ (2*ω) = (r ^ ω) ^ (2 : ℕ) := by
    rw [mul_comm,Real.rpow_mul hr.le,Real.rpow_two]
  have hRHS : (Real.sqrt (C*M) * (r ^ ω / r^2)) ^ (2 : ℕ) = C*M*(r ^ (2*ω) / r^4) := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hC hM),div_pow,← pow_mul,hPow]
  rw [← hRHS] at hSq
  exact le_of_not_gt fun h => (not_lt_of_ge hSq) (pow_lt_pow_left₀ h (by positivity) (by decide))

theorem rareEuclideanHeat_pointwise_L2 {t : ℝ} (ht : 0 < t) (u : EuclideanRealL2) (x : Coordinates 4) :
    ‖rareEuclideanHeatFn t u x‖ ≤ (4*Real.pi*t)⁻¹ * ‖u‖ := by
  have hC : 0 ≤ (4*Real.pi*t)⁻¹ := by positivity
  have hSq : ‖rareEuclideanHeatFn t u x‖ ^ (2 : ℕ) ≤ ((4*Real.pi*t)⁻¹ * ‖u‖) ^ (2 : ℕ) := by
    rw [Real.norm_eq_abs,sq_abs,mul_pow,inv_pow,← rareL2_integral_sq,← integral_const_mul]
    refine (rareEuclideanHeat_rowJensen ht u x).trans (integral_mono
      (rareEuclideanHeat_integrable_sq_row u ht x)
      ((rareEuclideanL2_integrable_sq u).const_mul _) fun y => ?_)
    exact mul_le_mul_of_nonneg_right (rareEuclideanHeat_bound ht.le (x-y)) (sq_nonneg _)
  exact le_of_not_gt fun h => (not_lt_of_ge hSq)
    (pow_lt_pow_left₀ h (mul_nonneg hC (norm_nonneg _)) (by decide))

/-- A Morrey bound below a fixed radius extends to all radii using the
global L² bound. -/
theorem rareMorrey_extend_large_radii (u : EuclideanRealL2) {ω M b : ℝ} (hω : 0 ≤ ω)
    (hb : 0 < b) (hMor : ∀ (x : Coordinates 4) {d : ℝ}, 0 < d → d ≤ b →
      (∫ y in Metric.closedBall x d, u y ^ (2 : ℕ)) ≤ M * d ^ (2*ω)) :
    let M' := max M (‖u‖ ^ (2 : ℕ) / b ^ (2*ω))
    0 ≤ M' ∧ ∀ (x : Coordinates 4) {d : ℝ}, 0 < d →
      (∫ y in Metric.closedBall x d, u y ^ (2 : ℕ)) ≤ M' * d ^ (2*ω) := by
  intro M'
  have hM : 0 ≤ M' := (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hb.le _)).trans (le_max_right _ _)
  refine ⟨hM,fun x d hd => ?_⟩
  by_cases h : d ≤ b
  · exact (hMor x hd h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd.le _))
  · calc
      _ ≤ ‖u‖ ^ (2 : ℕ) := by
        rw [← rareL2_integral_sq]
        exact integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => sq_nonneg _)
          (rareEuclideanL2_integrable_sq u)
      _ = (‖u‖ ^ (2 : ℕ) / b ^ (2*ω)) * b ^ (2*ω) :=
        (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hb _).ne').symm
      _ ≤ M' * b ^ (2*ω) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hb.le _)
      _ ≤ M' * d ^ (2*ω) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hb.le (le_of_not_ge h) (by positivity)) hM

end FixedMass
