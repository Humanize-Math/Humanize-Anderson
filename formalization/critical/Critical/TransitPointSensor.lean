import Critical.TransitPointSpread
import Critical.TransitPointPush

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointSensorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open scoped ContinuousMap

private theorem score_price {n : ℕ} [NeZero n] (x u : Fin n → ℝ) :
    ‖fderiv ℝ score x u‖ ≤ ‖u‖ := by
  have hl : LipschitzWith 1 (score (m := n)) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    exact score_stable a b fun i => (norm_le_pi_norm (a-b) i)
  have he : ‖fderiv ℝ score x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ score x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)

private theorem first_price {L H : ℝ} (hL : 0 ≤ L) (hs : Switch L) (hh : 0 < H)
    (x u : ℝ) : ‖fderiv ℝ (first H) x u‖ ≤ L/H*‖u‖ := by
  have hl : LipschitzWith ⟨L/H,by positivity⟩ (first H) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      refine (hs _ _).trans ?_
      rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh]
      change L*(|a-b|/H) ≤ L/H*|a-b|
      exact le_of_eq (by ring)
  have he : ‖fderiv ℝ (first H) x‖ ≤ L/H := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ (first H) x).le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

private theorem activate_price {L : ℝ} (hL : 0 ≤ L) (hs : Switch L)
    (η f g : C(UnitTorus,ℝ)) :
    ‖activateRate η f g‖ ≤ 2*L*‖g‖ := by
  have hl : LipschitzWith ⟨2*L,by positivity⟩ ψ :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      refine (hs _ _).trans ?_
      rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      change L*(2*|a-b|) ≤ 2*L*|a-b|
      exact le_of_eq (by ring)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  let y := f x + Shield.j₀ (η x)
  have he : ‖fderiv ℝ ψ y‖ ≤ 2*L := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ ψ y).le_opNorm (g x)).trans
    (mul_le_mul he (g.norm_coe_le_norm x) (norm_nonneg _) (by positivity))

/-- This constant is independent of the number of probes in the maximum. -/
def sensor (m : Method q.setup) :=
  (2*switch_exists.choose)^2 * m.d.squareConstant * (switch_exists.choose/m.H)^2

theorem sensor_nonneg (m : Method q.setup) : 0 ≤ sensor m :=
  mul_nonneg (mul_nonneg (sq_nonneg _) m.d.squareConstant_nonneg) (sq_nonneg _)

/-- Spatial L² control of the actual local reading velocities gives a supremum
bound on the inserted mask. -/
theorem mask_square {l : ℕ} (ht : s.grid.t (l+1) ≤ 1) (z : ℕ → Ω) (v : Input)
    (D : UnitTorusOperator)
    (hg : Integrable (fun x => ‖h.vectorRate l z v D x‖^2) volume) :
    ‖h.maskRate l z v D‖^2 ≤ sensor m/(s.grid.t (l+1))^2 *
        ∫ x, ‖h.vectorRate l z v D x‖^2 ∂volume := by
  let L := switch_exists.choose
  have hL : 0 ≤ L := switch_exists.choose_spec.1.le
  have hs : Switch L := switch_exists.choose_spec.2
  have hh := m.pos
  have hf : ∀ x, (h.outputRate l z v D x)^2 ≤ (L/m.H)^2 * ‖h.vectorRate l z v D x‖^2 := by
    intro x
    rw [← mul_pow,← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((first_price hL hs hh _ _).trans (mul_le_mul_of_nonneg_left (score_price _ _) (by positivity))) _
  have hr := Real.sqrt_pos.mpr (s.grid.pos (l+1))
  have hu := Real.sqrt_le_one.mpr ht
  have hd := m.d.spread_square hr hu hf (hg.const_mul ((L/m.H)^2))
  rw [integral_const_mul,show Real.sqrt (s.grid.t (l+1))^4 = (s.grid.t (l+1))^2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (s.grid.pos _).le]] at hd
  unfold Room.maskRate
  refine (pow_le_pow_left₀ (norm_nonneg _) (activate_price hL hs _ _ _) 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg (2*L))).trans_eq (by unfold sensor L; ring)

end Gauge.Shot
end Critical.Shield.Method.Vary
