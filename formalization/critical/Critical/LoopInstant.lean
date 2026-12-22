import Critical.LoopShifted
import Critical.LoopKineticDerivative

/-! Scale heat time by the square of the mollification radius
before integrating the signed spectral density. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

variable (m : UnitTorusMollifier)
def instantTerm (m : UnitTorusMollifier) (L : ℝ) (d k : I) (t : ℝ) :=
  L⁻¹^2 * heat 1 k d (L⁻¹^2*t) * change m L⁻¹ k

def instant (m : UnitTorusMollifier) (L : ℝ) (d : I) (t : ℝ) :=
  ∑' k, instantTerm m L d k t

theorem instant_mode (ht : 0 ≤ t) (hd : Short d) (L : ℝ) (k : I) :
    |instantTerm m L d k t| ≤ (8192*L⁻¹^4*t)*|change m L⁻¹ k| := by
  rw [instantTerm,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have he : matrixCube 1 0 := fun i j => by simp
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (wide_heat (t := L⁻¹^2*t) (by positivity) le_rfl (by norm_num) he k hd).2
    (sq_nonneg _)).trans_eq (by ring)) (abs_nonneg _)

theorem instant_price (hL : 0 < L) (ht : 0 ≤ t) (hd : Short d)
    (hi : Summable (fun k => |change m L⁻¹ k|)) (hb : ∑' k, |change m L⁻¹ k| ≤ L^4*C) :
    |instant m L d t| ≤ 8192*C*t := by
  have hh := (Kinetic.estimate (hi.hasSum.mul_left (8192*L⁻¹^4*t))
    (g := fun k => instantTerm m L d k t) (instant_mode m ht hd L)).2
  exact hh.trans ((mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ 8192*L⁻¹^4*t)).trans_eq (by field_simp;ring))

theorem instant_interval (ht : 0 < T) (hd : Short d)
    (hi : Summable (fun k => |change m L⁻¹ k|)) :
    IntervalIntegrable (instant m L d) volume 0 T ∧
    (∫ t in (0:ℝ)..T, instant m L d t) = readJet m L⁻¹ (L⁻¹^2*T) 1 d := by
  let D (k : I) := (8192*L⁻¹^4*T)*|change m L⁻¹ k|
  have hs : Summable D := hi.mul_left _
  have hx (k : I) (t : ℝ) (hh : t ∈ Icc 0 T) : |instantTerm m L d k t| ≤ D k :=
    (instant_mode m hh.1 hd _ k).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh.2 (by positivity)) (abs_nonneg _))
  have hc (k : I) : Continuous (instantTerm m L d k) :=
    (continuous_const.mul ((heat_cont 1 k d).comp (continuous_const.mul continuous_id))).mul
      continuous_const
  have hh : ContinuousOn (instant m L d) (uIcc 0 T) := by
    rw [uIcc_of_le ht.le]
    exact continuousOn_tsum (f := instantTerm m L d) (fun k => (hc k).continuousOn) hs
      (fun k t hh => (Real.norm_eq_abs _).trans_le (hx k t hh))
  refine ⟨hh.intervalIntegrable,?_⟩
  have hf := integrate_absolute (f := instant m L d) (F := instantTerm m L d)
    ht.le hs (fun k => (hc k).intervalIntegrable _ _)
    (fun t hz k => hx k t ⟨hz.1.le,hz.2⟩) (fun t hz =>
      (Summable.of_norm_bounded _ hs (fun k => (Real.norm_eq_abs _).trans_le
        (hx k t ⟨hz.1.le,hz.2⟩))).hasSum)
  refine hf.unique ?_
  refine (readJet_sum m (by positivity) Kinetic.identity_cube hd hi).congr_fun ?_
  intro k
  unfold instantTerm
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    ← smul_eq_mul (L⁻¹^2),intervalIntegral.smul_integral_comp_mul_left (heat 1 k d),mul_zero,
    heat_integral Kinetic.identity_cube]

end Critical.TwoLoop.Return.Difference
