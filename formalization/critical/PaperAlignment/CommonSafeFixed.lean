import Critical.TransitArcScalarFixedWindow
import Critical.TransitArcScalarAbsorb
noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance commonSafeFixedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}

open Tangent.Origin
variable {N : ℝ}

def SafeFixedWindow (N : ℝ) : Prop :=
  ∀ (a L : Coordinates.Kinetic) {s : ℝ}, 0 < s → Real.sqrt s ≤ 1/N →
    ‖a‖ ≤ radius → ‖a‖ ≤ 1/Tangent.Origin.root N^50 → ‖L‖ ≤ 1 →
    |(∑' k, wire none s k)-leading a| ≤ 1/Tangent.Origin.root N^48 ∧
    |(∑' k, fixedTerm L s k)-leadingMark a L| ≤ 1/Tangent.Origin.root N^48

theorem safe_fixed_windows : ∀ᶠ N in atTop, SafeFixedWindow N := by
  obtain ⟨A,hA⟩ := nearby
  filter_upwards [eventually_ge_atTop (12:ℝ),
    grows.eventually (eventually_ge_atTop (2:ℝ)),
    grows.eventually (eventually_ge_atTop A),
    grows.eventually (eventually_ge_atTop (wireCost none)),
    grows.eventually (eventually_ge_atTop (992*spreadCost))]
    with N hn ht h₀ h₁ h₂ a L s hs hq ha ha' hL
  have hp : 0 < N := by linarith only [hn]
  have hr : 1 ≤ Tangent.Origin.root N := by linarith only [ht]
  have hu := zero_lt_one.trans_le hr
  have he : s ≤ 1/12 := by
    have hh := hq.trans (one_div_le_one_div_of_le (by norm_num) hn)
    rw [← Real.sq_sqrt hs.le]
    exact (pow_le_of_le_one (Real.sqrt_nonneg _) (hh.trans (by norm_num))
      (by decide : (2:ℕ) ≠ 0)).trans hh
  have hb : Tangent.Origin.root N*(1/N) + Tangent.Origin.root N*(1/Tangent.Origin.root N^50) ≤
      1/Tangent.Origin.root N^48 := by
    have hc : 1/N ≤ 1/Tangent.Origin.root N^50 := by
      exact (le_of_eq (congrArg (fun x : ℝ => 1/x) (hundred hp).symm)).trans
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr (by decide)))
    have hd := mul_le_mul_of_nonneg_left hc hu.le
    refine le_trans (add_le_add hd le_rfl) ?_
    generalize Tangent.Origin.root N = X at hu ht ⊢
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ X^49 by positivity)]
  have h₄ := mul_le_mul h₀ ha' (norm_nonneg _) hu.le
  constructor
  · have hh := wire_rate none hs (he.trans (by norm_num))
    exact (abs_sub_le _ (8*target none) _).trans ((add_le_add
      (hh.trans (mul_le_mul h₁ hq (Real.sqrt_nonneg _) hu.le))
      ((hA.value a ha).trans h₄)).trans hb)
  have hh := (fixedTerm_rate L hs he).2
  have hc := spreadCost_pos
  exact (abs_sub_le _ (8*target (some L)) _).trans ((add_le_add
    (hh.trans ((mul_le_of_le_one_right (by positivity) hL).trans
      (mul_le_mul h₂ hq (Real.sqrt_nonneg _) hu.le)))
    ((hA.derivative a ha L).trans ((mul_le_of_le_one_right
      (mul_nonneg hA.positive (norm_nonneg _)) hL).trans h₄))).trans hb)

end Critical.LinearFlow.Meter.Trace
namespace Critical.Tangent.Cubic.Feed.Scalar
open Origin
set_option maxHeartbeats 320000

variable {N b v d e d' e' r t Y Z : ℝ}
local notation "H" => Origin.root N

theorem safe_small_weight (hn : Wide N) (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^75)
    (hd : |d'-d| ≤ 1/(H)^48) (he : |e'-e| ≤ 1/(H)^48) :
    |(d'-d)*b^2| + |2*(d'-d)*b*v| + |(e'-e)*b^2| ≤ residual N r t/2 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hu := zero_lt_one.trans_le hh
  have h₀ : |b| ≤ 1/(H)^75 := hb.trans (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ hh (by decide)))
  have h₁ := mul_le_mul hb h₀ (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hb hv (abs_nonneg _) (by positivity)
  rw [sq b,mul_assoc (2*(d'-d))]
  simp only [abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  have hr : 8 ≤ (H)^18 := (show 8 ≤ H by linarith only [hn.2.1]).trans (le_self_pow₀ hh (by decide))
  refine (add_le_add (add_le_add (mul_le_mul hd h₁ (by positivity) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hd zero_le_two) h₂ (by positivity) (by positivity)))
    (mul_le_mul he h₁ (by positivity) (by positivity))).trans ?_
  have hd' : 1/(H)^204 ≤ residual N r t := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos (r-t)).le) (by positivity))
    rw [one_div_mul_one_div]
    congr 1
    rw [show (204:ℕ)=100+4+100 by decide,pow_add,pow_add,hundred hp]
  refine le_trans ?_ (div_le_div_of_nonneg_right hd' zero_le_two)
  generalize ha : H = A at *
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ A^204)]

theorem safe_absorb (hn : Wide N) (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^75)
    (hd : |d'-d| ≤ 1/(H)^48) (he : |e'-e| ≤ 1/(H)^48)
    (h : |Y-d'*b^2| + |Z-(2*d'*b*v+e'*b^2)| ≤ residual N r t/2) :
    |Y-d*b^2| + |Z-(2*d*b*v+e*b^2)| ≤ residual N r t := by
  have hh := safe_small_weight (r:=r) (t:=t) hn hb hv hd he
  have ha := abs_sub_le Y (d'*b^2) (d*b^2)
  have hc := abs_sub_le Z (2*d'*b*v+e'*b^2) (2*d*b*v+e*b^2)
  rw [← sub_mul] at ha
  rw [show 2*d'*b*v+e'*b^2 - (2*d*b*v+e*b^2) =
    2*(d'-d)*b*v + (e'-e)*b^2 by ring] at hc
  linarith only [h,hh,ha,hc,abs_add_le (2*(d'-d)*b*v) ((e'-e)*b^2)]

end Critical.Tangent.Cubic.Feed.Scalar
