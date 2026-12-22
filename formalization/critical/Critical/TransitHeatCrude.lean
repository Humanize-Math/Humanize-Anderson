import Critical.TransitHeatFace
import Critical.TransitHeatVolume
import Critical.TransitPointCrude

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatCrudeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot

private theorem window_speed {v : Input} : ‖kinetic v.2.1‖ ≤ ‖v‖ :=
  (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
    ((norm_fst_le v.2).trans (norm_snd_le v)))

private theorem small_stage (X : ℝ) (hx : 256 ≤ X) :
    4*X^4 * (2*(1+(X^4+X)*X)) ≤ X^10 := by
  have hn : 1 ≤ X := by linarith
  have he : X ≤ X^4 := by simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ 4)
  have hc : 1+(X^4+X)*X ≤ 3*X^5 := by
    nlinarith only [one_le_pow₀ hn (n := 5),mul_le_mul_of_nonneg_right he
      (show 0 ≤ X by linarith only [hn])]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (show 24 ≤ X by linarith only [hx])
    (show 0 ≤ X^9 by positivity)]


namespace Room
variable (h : s.Room w) {i : ℕ} (hi : i < s.grid.k) {X : ℝ} (ha : s.Account X)
local notation "b₀" => h.faceContact hi

include ha in
theorem window_stage (hA : 8*(2+1+B+1)+2 ≤ A) (z : ℕ → Ω) :
    (b₀).base⁻¹ ≤ 2*(X^3) ∧ ‖(b₀).G z‖ ≤ X^3 ∧
      ‖(b₀).b.V z‖ ≤ (X^3)^4 ∧ ‖(b₀).a.L (b₀).s‖ ≤ X^3 := by
  have hp := (b₀).positive
  have hβ := q.beta
  have ht : (b₀).S ≤ 1 := by rw [h.face_time hi]; exact s.grid.unit _ hi
  have hh : (b₀).S⁻¹ ≤ X^3 := by
    have hu := pow_le_pow_left₀ (Real.exp_pos _).le (heat_floor s hA hi) 2
    rw [Real.sq_sqrt (s.grid.pos _).le,← Real.exp_nat_mul] at hu
    rw [h.face_time hi]
    refine (inv_anti₀ (Real.exp_pos _) hu).trans_eq ?_
    rw [ha.ambient,← Real.exp_nat_mul,← Real.exp_neg]
    push_cast
    ring_nf
  have hy : X ≤ X^3 := le_self_pow₀ ha.one (by decide)
  refine ⟨?_,?_,((h.bounded hi.le (restore W z)).trans ha.spread).trans
    (pow_le_pow_left₀ ha.pos.le hy 4),?_⟩
  · have huh : Real.exp (-(b₀).S) ≤ 1/((b₀).S+1) := by
      rw [Real.exp_neg,one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
    have h₀ : (b₀).S/2 ≤ (b₀).base := by
      rw [Contact.base_eq]
      have h₁ : 1/((b₀).S+1) ≤ 1-(b₀).S/2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [mul_le_of_le_one_right hp.le ht]
      linarith only [huh,h₁]
    refine (inv_anti₀ (half_pos hp) h₀).trans ?_
    rw [inv_div,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  · refine (show ‖(b₀).G z‖ ≤ (b₀).S/β from ((b₀).solve z).choose_spec.2).trans ?_
    exact (div_le_div_of_nonneg_right ht hβ.le).trans ((one_div_le_one_div_of_le
      (half_pos hβ) (by linarith only [hβ])).trans (ha.gap.trans hy))
  · unfold RealAxis.HeatSymbol.L
    exact (torusFourierMultiplier_norm_le _ _ _).trans hh

include ha in
theorem window_bound (hA : 8*(2+1+B+1)+2 ≤ A) {v : Input} (hv : ‖v‖ ≤ Real.exp (8*A))
    (z : ℕ → Ω) (T U : UnitTorusOperator) :
    ‖sandwich (b₀) z v.2.1 (T+U)‖ ≤ (X^3)^14*(1+‖T‖+‖U‖) := by
  let R := X^3
  have hx : 256 ≤ R := ha.large.trans (le_self_pow₀ ha.one (by decide))
  have hr : 1 ≤ R := by linarith
  have hn := zero_lt_one.trans_le hr
  have hp := (b₀).base_pos
  obtain ⟨hl,hg,hw,hm⟩ := h.window_stage hi ha hA z
  have hd : ‖kinetic v.2.1‖ ≤ R^4 := (window_speed.trans hv).trans ((le_of_eq
    (show Real.exp (8*A) = X^4 by
      rw [ha.ambient,← Real.exp_nat_mul]; push_cast; ring_nf)).trans
        (pow_le_pow_left₀ ha.pos.le (le_self_pow₀ ha.one (by decide)) _))
  change (b₀).base⁻¹ ≤ 2*R at hl
  change ‖(b₀).G z‖ ≤ R at hg
  change ‖(b₀).b.V z‖ ≤ R^4 at hw
  change ‖(b₀).a.L (b₀).s‖ ≤ R at hm
  change _ ≤ R^14*(1+‖T‖+‖U‖)
  have he : ‖insertion (b₀) z v.2.1‖ ≤ R^10 := by
    refine (insertion_norm _ _ _).trans (le_trans ?_ (small_stage R hx))
    gcongr
  have h₀ : ‖insertion (b₀) z v.2.1 + (T+U)*(b₀).G z‖ ≤ R^10*(1+‖T‖+‖U‖) := by
    have hu := hg.trans (show R ≤ R^10 by
      simpa using pow_le_pow_right₀ hr (by decide : 1 ≤ 10))
    exact ((norm_add_le _ _).trans (add_le_add he ((norm_mul_le _ _).trans
      (mul_le_mul (norm_add_le _ _) hu (norm_nonneg _) (by positivity))))).trans_eq (by ring)
  rw [Shot.sandwich]
  refine (norm_smul_le ((-((b₀).base^2)⁻¹:ℝ):ℂ)
      ((b₀).G z * (insertion (b₀) z v.2.1 + (T+U)*(b₀).G z))).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ ((b₀).base^2)⁻¹),← inv_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) ((norm_mul_le _ _).trans
    (mul_le_mul hg h₀ (norm_nonneg _) hn.le)) (norm_nonneg _) (by positivity)).trans ?_
  rw [show (2*R)^2*(R*(R^10*(1+‖T‖+‖U‖))) = (4*R^13)*(1+‖T‖+‖U‖) by ring]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (show 4 ≤ R by linarith only [hx]) (by positivity : 0 ≤ R^13)).trans_eq
      (by ring)) (by positivity)


end Room

end Gauge
end Critical.Shield.Method.Vary
