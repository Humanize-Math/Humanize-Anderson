import Critical.TransitArcScalarHeatChange
import Critical.TransitArcScalarShapeBound

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4



open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

def template (b s : ℝ) (k : I) := b^2 * kernelSum s k

def templateMark (b v s : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  2*b*v*kernelSum s k + b^2*insertedSum s L k

theorem template_price (hn : Wide N) (hs : 0 < s) (hL : ‖L‖ ≤ 1)
    (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^25) (k : I) :
    |template b s k| ≤ 1/(H)^123*s ∧ |templateMark b v s L k| ≤ 1/(H)^123*s := by
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hp := zero_lt_one.trans_le hh
  have hh₁ : 76 ≤ H := by linarith only [hn.2.1]
  have h₀ : |b| ≤ 1/(H)^25 := hb.trans (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ hh (by decide)))
  have ht : |b| * |b| ≤ 1/(H)^124 :=
    (mul_le_mul hb h₀ (abs_nonneg _) (by positivity)).trans_eq (by rw [one_div_mul_one_div,← pow_add])
  have ht' : |b| * |v| ≤ 1/(H)^124 :=
    (mul_le_mul hb hv (abs_nonneg _) (by positivity)).trans_eq (by rw [one_div_mul_one_div,← pow_add])
  have he : 76*(1/(H)^124*s) ≤ 1/(H)^123*s := by
    refine (mul_le_mul_of_nonneg_right hh₁ (by positivity : 0 ≤ 1/(H)^124*s)).trans_eq ?_
    field_simp;ring
  constructor
  · rw [template,abs_mul,sq b,abs_mul]
    exact (mul_le_mul ht (kernel_bound hs k) (abs_nonneg _) (by positivity)).trans
      (le_trans (by linarith only [show 0 ≤ 1/(H)^124*s by positivity] :
        1/(H)^124*(6*s) ≤ 76*(1/(H)^124*s)) he)
  unfold templateMark
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2),sq b]
  rw [mul_assoc (2:ℝ) |b|]
  exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ht' zero_le_two)
    (kernel_bound hs k) (abs_nonneg _) (by positivity))
    (mul_le_mul ht (insertion_bound hs hL k) (abs_nonneg _) (by positivity))).trans
      (le_trans (le_of_eq (by ring)) he)

theorem join_price (hn : Wide N) (r t : ℝ) :
    2*(128*Stay.traceMass)*(4*cornerCost N r t 111) +
      2*((4*(H)/N)*(256*Stay.traceMass))*(1/(H)^123) ≤ residual N r t/8 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hu := zero_lt_one.trans_le hh
  have hs : 256*Stay.traceMass ≤ H := hn.2.2
  have he : 128 ≤ H := by linarith only [hn.2.1]
  have hw : (H)^100 = N := hundred hp
  have h₀ : 0 ≤ Stay.traceMass := Stay.traceMass_nonneg
  unfold cornerCost residual
  generalize Origin.root N = X at hh hu hs he hw ⊢
  subst N
  let Z := 1/X^100 + Real.exp (r-t)
  have hz : 0 < Z := by unfold Z;positivity
  have h₁ : 2*(128*Stay.traceMass)*(4*(1/X^111*Z)) ≤ 1/(X^100*X^4)*Z/16 := by
    refine le_trans (b:=X*(4*(1/X^111*Z))) (mul_le_mul_of_nonneg_right
      (by linarith only [hs]) (by positivity)) ?_
    have h₀' : 64 ≤ X^6 := le_trans (by linarith only [he] : 64 ≤ X) (le_self_pow₀ hh (by decide))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₀'
      (by positivity : 0 ≤ Z/(16*X^110)) |>.trans_eq ?_)
    · field_simp;ring
    field_simp;ring
  have h₂ : 2*((4*X/X^100)*(256*Stay.traceMass))*(1/X^123) ≤ 1/(X^100*X^4)*Z/16 := by
    have hu' : 1/X^100 ≤ Z := le_add_of_nonneg_right (Real.exp_pos _).le
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 1/(X^100*X^4))) (by norm_num))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*X/X^100))
      zero_le_two) (by positivity : 0 ≤ 1/X^123)).trans ?_
    have h₀' : 128 ≤ X^17 := he.trans (le_self_pow₀ hh (by decide))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₀'
      (by positivity : 0 ≤ 1/(16*X^221)) |>.trans_eq ?_)
    · field_simp;ring
    field_simp;ring
  exact (add_le_add h₁ h₂).trans_eq (by unfold Z;ring)

end Critical.Tangent.Cubic.Feed.Scalar
