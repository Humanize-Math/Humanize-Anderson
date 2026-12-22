import Critical.JointHighDense

/-! No product limit hypothesis is needed when the number of earlier
insertions stays bounded. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

variable {ω : ℕ → Space Ω} {R : Point.High.Inverse} {d : ℕ} {h : EuclideanRealL2}

theorem early (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) :
    ∀ᶠ n in atTop, (v n).index = 0 := by
  let G := (1+q.setup.g)^(d+1)
  have hc := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 20)).comp hN).pow 2).mul_const G
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at hc
  filter_upwards [hN.eventually (eventually_ge_atTop (2:ℝ)),hc.eventually
    (gt_mem_nhds zero_lt_one)] with n hn hc
  let b := v n
  have he : b.fine < b.a.r.logPoint 0 := by
    have hh := (hv n).few (hj n)
    rw [← (hv n).record.origin.at_start] at hh
    rw [← Real.exp_lt_exp,Mesh.logPoint,min_eq_left (Nat.zero_le _),
      Real.exp_log (Real.sqrt_pos.mpr (b.a.r.pos _)),fine,fineTime_eq]
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt (b.a.r.pos _).le]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_lt
      ((mul_assoc _ _ _).symm.trans_lt (mul_lt_of_lt_one_left (b.a.r.pos 0) hc))
  obtain ⟨c,hc⟩ := (hv n).cut hn
  rw [← hc]
  cases c with
  | initial _ => rfl
  | mesh i _ hi _ => exact (not_le.mpr he ((b.a.r.logPoint_mono (Nat.zero_le i)).trans hi)).elim

private theorem pair_loss (w : Window) (V : UnitTorusOperator) {K : ℝ} (hb : w.t*‖V‖ ≤ K)
    (k y : EuclideanRealL2) (u : UnitTorusL2) :
    |w.t*(⟪w.view.adjoint k,-V (w.view.adjoint y)⟫_ℂ).re -
      w.t*(⟪w.view.adjoint k,-V u⟫_ℂ).re| ≤ K*‖k‖*‖u-w.view.adjoint y‖ := by
  rw [← mul_sub,← Complex.sub_re,← inner_sub_right,neg_sub_neg,← map_sub,abs_mul,abs_of_pos w.pos]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _)) w.pos.le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (w.lift_norm k) (V.le_opNorm _) (norm_nonneg _) (norm_nonneg _)) w.pos.le).trans ?_
  rw [mul_left_comm ‖k‖,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _)

theorem Limits.initial_frozen (hl : Limits v ω R)
    (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) (a : Direct.List)
    (hu : ∀ᶠ n in atTop, ω n ∉ changed φ (Seed.copy W 0) B (v n).a.i)
    (ht : ∀ i, Tendsto (fun n => compactFamily W φ v a n (ω n) i) atTop
      (𝓝 ⟪a.test i,h⟫_ℝ)) :
    Frozen v ω h R := by
  intro f k
  have hs := (hl.strong hv hN hj f.asLp).norm.const_mul (Direct.price q d * ‖k.asLp‖)
  rw [norm_zero,mul_zero] at hs
  refine (initial_limit hv hN hj a hu ht k (R f.asLp)).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hs)
  filter_upwards [early hv hN hj] with n hn
  rw [Real.dist_eq,frozenProduct,hn,← Valid.response_eq (hv n),← Valid.solution_eq (hv n)]
  exact pair_loss ((v n).window (ω n)) _ ((hv n).price (hj n) _ _ (Nat.zero_le _))
    k.asLp (R f.asLp) ((v n).solution (ω n) f.asLp)

end PointCut.Look
end Critical.Shield.Method
