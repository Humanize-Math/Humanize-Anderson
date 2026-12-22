import Critical.TransitHeatTileMoment
import Critical.TransitHeatDiscount
import Critical.TransitHeatActivation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatTilePriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Room

private theorem tile_remainder (m : Method q.setup) :
    ∀ᶠ A : ℝ in atTop, ∀ {j : ℕ}, ((j+1:ℕ):ℝ) ≤ q.setup.loss.K*A →
      let X := Real.exp (2*A)
      let η := heatReserve m
      let Z := ((j+1:ℕ):ℝ)*(2*(1+faceReserve m (crudePrice m) A+faceReserve m (crudePrice m) A))
      Real.exp (-η*A)*((X^3)^14*Z) + 2*Real.exp (-η*A)*Z ≤ Real.exp (-(2)*A) := by
  have hβ := q.beta
  filter_upwards [eventually_ge_atTop (0:ℝ), polynomial_margin (18*q.setup.loss.K) 1
    (by linarith : 2 < 6+β)] with A hA hT j hj X η Z
  let R := faceReserve m (crudePrice m) A
  have hh := historyExponent_nonneg m
  have hr : 1 ≤ R := Real.one_le_exp_iff.mpr (by positivity)
  have he : Z ≤ 6*q.setup.loss.K*A*R := by
    change ((j+1:ℕ):ℝ)*(2*(1+R+R)) ≤ _
    have hl := q.setup.loss.pos
    exact (mul_le_mul hj (by linarith : 2*(1+R+R) ≤ 6*R)
      (by linarith) (by positivity)).trans_eq (by ring)
  have hy : 1 ≤ (X^3)^14 := one_le_pow₀ (one_le_pow₀
    (Real.one_le_exp_iff.mpr (by positivity)))
  have hz : 0 ≤ Z := by unfold Z faceReserve; positivity
  have hg : Real.exp (-η*A)*((X^3)^14*Z) + 2*Real.exp (-η*A)*Z ≤
      Real.exp (-η*A)*(3*(X^3)^14*Z) := by
    have hu := mul_le_mul_of_nonneg_right hy (mul_nonneg (Real.exp_pos (-η*A)).le hz)
    linarith only [hu]
  refine hg.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 3*(X^3)^14 by positivity)) (Real.exp_pos _).le).trans (le_trans ?_ hT))
  rw [pow_one]
  have hx : Real.exp (-η*A)*(X^3)^14*R = Real.exp (-(6+β)*A) := by
    unfold X R η faceReserve heatReserve
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [← hx]
  exact le_of_eq (by ring)


def tilePrice (v : Input) (A D : ℝ) :=
  Real.exp (A/64) * (‖kinetic v.2.1‖+D+Real.exp (-2*A))

theorem tile_price (m : Method q.setup) (n d p : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {j : ℕ}, j < s.grid.k →
      ∀ (v : Input) {D P : ℝ}, 0 ≤ D → 0 ≤ P → P ≤ 1 →
      (n:ℝ)*(A^p*gridPrice m v A D (Real.exp (2*A)) (heatReserve m) P j d) ≤
        tilePrice v A D := by
  let L : ℝ := 576^4
  have hL : 1 ≤ L := by norm_num [L]
  have hl := zero_lt_one.trans_le hL
  filter_upwards [tile_remainder m,eventually_ge_atTop (1:ℝ),
    polynomial_margin (8*(n:ℝ)*L) (p+(8+3*d))
      (show -(1/64:ℝ) < 0 by norm_num)] with A hr ha hp s j hj v D P hd hP hu
  let t := L*A^(8+3*d)
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ ha)
  have hn := zero_lt_one.trans_le ha
  have hx : 0 ≤ Real.exp (-2*A) := (Real.exp_pos _).le
  have hf : 0 ≤ ‖kinetic v.2.1‖+D+Real.exp (-2*A) := by positivity
  have hv : ‖kinetic v.2.1‖ * Real.sqrt P ≤ t*‖kinetic v.2.1‖ :=
    (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.mpr hu)).trans
      (le_mul_of_one_le_left (norm_nonneg _) ht)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd
    (Real.rpow_le_one hP hu (by norm_num : (0:ℝ) ≤ 63/128))) (zero_le_one.trans ht)
  have he := (hr (j:=j) ((Nat.cast_le.mpr hj).trans s.grid.count)).trans (le_mul_of_one_le_left hx ht)
  rw [neg_zero,zero_mul,Real.exp_zero,mul_one,show -(-(1/64:ℝ))*A = A/64 by ring] at hp
  unfold gridPrice wholePrice tilePrice
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hv h₁) he) (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num : (0:ℝ) ≤ 4)) (pow_nonneg hn.le p)) (Nat.cast_nonneg n)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hp hf)
  rw [pow_add A p]
  unfold t
  ring

end Room

end Gauge
end Critical.Shield.Method.Vary
