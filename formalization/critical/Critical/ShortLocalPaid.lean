import Critical.ShortLocalPrice

/-! Payment of the exterior and distant estimates at a fixed
choice of constants, uniformly in the conditional radius. -/
noncomputable section
namespace Critical.ShortTest.ShortAt.Locality
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open Trajectory.FirstContact Decay RealAxis.HeatSymbol Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000

variable {l : C(UnitTorus,ℝ)} {S T : UnitTorusOperator} {δ κ w M N K c B : ℝ}


def stretch (N : ℝ) := N^(1/50:ℝ)

structure Paid (N κ C δ K : ℝ) : Prop where
  positive : 1 ≤ N
  first : 3*(1+2*Real.pi) ≤ N
  second : 30/κ ≤ N
  outside : Real.exp (-(N^2)) ≤ ShortAt.outside N K
  qt : 2*C ≤ Real.exp N
  free : 2 ≤ Real.exp N
  large : 2*stretch N^2 ≤ Real.exp N
  part : 12*C^2 ≤ Real.exp N
  lower : 2/δ ≤ Real.exp N
  upper : 2/δ*stretch N^2 ≤ Real.exp N

variable {C : ℝ}

theorem stretch_lb (hn : 1 ≤ N) : 1 ≤ stretch N := Real.one_le_rpow hn (by norm_num)
theorem stretch_ub (hn : 1 ≤ N) : stretch N ≤ N :=
  (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/50 ≤ 1)).trans_eq (Real.rpow_one _)

theorem eventually_paid (κ C : ℝ) (hd : 0 < δ) (hk : 0 < K) :
    ∀ᶠ N in atTop, Paid N κ C δ K := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (3*(1+2*Real.pi)),
    eventually_ge_atTop (30/κ),exp_outside hk,exp_dominates (2*C) 0,
    exp_dominates 2 2,exp_dominates (12*C^2) 0,exp_dominates (2/δ) 2]
      with N hn hn' hn'' ho h₁ h₂ h₃ h₄
  rw [pow_zero,mul_one] at h₁ h₃
  have he := pow_le_pow_left₀ (zero_le_one.trans (stretch_lb hn)) (stretch_ub hn) 2
  have hu : 1 ≤ N^2 := one_le_pow₀ hn
  exact ⟨hn,hn',hn'',ho,h₁,(le_mul_of_one_le_right (by norm_num) hu).trans h₂,
    (mul_le_mul_of_nonneg_left he (by norm_num)).trans h₂,h₃,
    (le_mul_of_one_le_right (by positivity) hu).trans h₄,
    (mul_le_mul_of_nonneg_left he (by positivity)).trans h₄⟩

variable (hw : 0 < w) (hu : stretch N*w ≤ 1) (hk : 0 < κ)
  (h : Paid N κ C δ K) (hp : Pair (Decay.radial 0 (stretch N*w) κ) T (Real.exp N^9))

include hu hk h hp
theorem paid_cut {E : Set UnitTorus} (hE : MeasurableSet E) (he : middleBall N w ⊆ E)
    (u : UnitTorusL2) :
    ‖(T * cutWeight hw N) u - cellProject E hE ((T * cutWeight hw N) u)‖ ≤
      Real.exp (-(N^2))*‖u‖ := by
  have hm := stretch_lb h.positive
  refine (hp.cut_bound hw (mul_pos (zero_lt_one.trans_le hm) hw) hu hk hE he u).trans ?_
  rw [← mul_assoc (Real.exp N^9),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (gap_exp hk h.positive h.first h.second hm (stretch_ub h.positive) hw) (norm_nonneg _)

theorem paid_rows :
    ‖(T * cutWeight hw N) - middleCut N w * (T * cutWeight hw N)‖ ≤ outside N K := by
  refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos (-(N^2))).le ?_) h.outside
  intro u
  exact paid_cut hw hu hk h hp measurableSet_closedBall (Set.Subset.refl _) u

theorem paid_distant (hc : c ≤ 1) (u : UnitTorusL2) :
    Real.sqrt (∫ x in (shortBall N w)ᶜ, ‖(T*cutWeight hw N) u x‖^2
      ∂(volume : Measure UnitTorus)) ≤ Real.exp (-(c*N^2))*‖u‖ := by
  let E := shortBall N w
  have hE : MeasurableSet E := measurableSet_closedBall
  have he : middleBall N w ⊆ E := Metric.closedBall_subset_closedBall
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 24))
  let v := (T * cutWeight hw N) u
  have hx : ‖v - cellProject E hE v‖^2 = ∫ x in Eᶜ, ‖v x‖^2 ∂(volume : Measure UnitTorus) := by
    rw [← spatial_sq,← integral_indicator hE.compl]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub v (cellProject E hE v),cellProject_ae E hE v] with x hx hy
    rw [hx,Pi.sub_apply,hy]
    by_cases h : x ∈ E <;> simp [h]
  rw [← hx,Real.sqrt_sq (norm_nonneg _)]
  exact (paid_cut hw hu hk h hp hE he u).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left (sq_nonneg _) hc))) (norm_nonneg _))

end Critical.ShortTest.ShortAt.Locality
