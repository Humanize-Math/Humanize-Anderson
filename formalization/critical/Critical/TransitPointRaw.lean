import Critical.TransitPointJet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointRawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


variable {X : ℝ} (ha : s.Account X) {v : Input}

private theorem speed {v : Input} : ‖kinetic v.2.1‖ ≤ ‖v‖ :=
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

include ha in
theorem stage_bounds (hx : -A/100 ≤ x) (hb : x ≤ 0) (z : ℕ → Ω) :
    (b₀).base⁻¹ ≤ 2*X ∧ ‖(b₀).G z‖ ≤ X ∧
      ‖(b₀).b.V z‖ ≤ X^4 ∧ ‖(b₀).a.L (b₀).s‖ ≤ X := by
  have hp := (b₀).positive
  have hβ := q.beta
  have ht : (b₀).S ≤ 1 := by
    rw [r.contact_exp h,Real.exp_le_one_iff]
    linarith
  have hh : (b₀).S⁻¹ ≤ X := by
    rw [r.contact_exp h,ha.ambient,← Real.exp_neg,Real.exp_le_exp]
    linarith only [s.pos,hx]
  refine ⟨?_,?_,(h.bounded r.bound (restore W z)).trans ha.spread,?_⟩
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
      (half_pos hβ) (by linarith only [hβ])).trans ha.gap)
  · unfold RealAxis.HeatSymbol.L
    exact (torusFourierMultiplier_norm_le _ _ _).trans hh

include ha in
theorem raw_bound (hx : -A/100 ≤ x) (hb : x ≤ 0) (hv : ‖v‖ ≤ Real.exp (8*A))
    (z : ℕ → Ω) (T U : UnitTorusOperator) :
    ‖sandwich (b₀) z v.2.1 (T+U)‖ ≤ X^14*(1+‖T‖+‖U‖) := by
  have hn := ha.pos
  have hp := (b₀).base_pos
  obtain ⟨hl,hg,hw,hm⟩ := r.stage_bounds h ha hx hb z
  have hd : ‖kinetic v.2.1‖ ≤ X^4 := (speed.trans hv).trans_eq (by
    rw [ha.ambient,← Real.exp_nat_mul]; push_cast; ring_nf)
  have he : ‖insertion (b₀) z v.2.1‖ ≤ X^10 := by
    refine (insertion_norm _ _ _).trans (le_trans ?_ (small_stage X ha.large))
    gcongr
  have h₀ : ‖insertion (b₀) z v.2.1 + (T+U)*(b₀).G z‖ ≤ X^10*(1+‖T‖+‖U‖) := by
    have hu := hg.trans (show X ≤ X^10 by
      simpa using pow_le_pow_right₀ ha.one (by decide : 1 ≤ 10))
    exact ((norm_add_le _ _).trans (add_le_add he ((norm_mul_le _ _).trans
      (mul_le_mul (norm_add_le _ _) hu (norm_nonneg _) (by positivity))))).trans_eq (by ring)
  rw [sandwich]
  refine (norm_smul_le ((-((b₀).base^2)⁻¹:ℝ):ℂ)
      ((b₀).G z * (insertion (b₀) z v.2.1 + (T+U)*(b₀).G z))).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ ((b₀).base^2)⁻¹),← inv_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) ((norm_mul_le _ _).trans
    (mul_le_mul hg h₀ (norm_nonneg _) hn.le)) (norm_nonneg _) (by positivity)).trans ?_
  rw [show (2*X)^2*(X*(X^10*(1+‖T‖+‖U‖))) = (4*X^13)*(1+‖T‖+‖U‖) by ring]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (show 4 ≤ X by linarith only [ha.large]) (by positivity : 0 ≤ X^13)).trans_eq
      (by ring)) (by positivity)

end Gauge.Shot
end Critical.Shield.Method.Vary
