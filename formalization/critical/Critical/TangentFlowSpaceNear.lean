import Critical.TangentFlowSpaceScale


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance ovSpaceNearProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

/-- A point moment and a separate large-distance comparison. Here d is a
sum of at most seven physical distances. Their use avoids any stationarity
condition on the tangent or on its discarded event. -/
structure Near (s r d A : ℝ) (u : ℂ) : Prop where
  point : ‖u‖ ≤ A
  outer : r*Real.sqrt s ≤ d → ‖u‖ ≤ A*(Real.exp (-(2*(d/(r*Real.sqrt s)))) + s^20)

namespace Near

theorem nonneg (h : Near s r d A u) : 0 ≤ A := (norm_nonneg _).trans h.point

theorem combine {D γ : ℝ} (hs : 0 < s) (hr : 1 ≤ r)
    (hu : ‖u‖ ≤ A)
    (ho : r*Real.sqrt s ≤ d → ‖u‖ ≤ D*Real.exp (-(γ*(d/Real.sqrt s))) + A*s^20)
    (hD : D ≤ A*Real.exp (γ*r-2)) (hγ : 2 ≤ γ*r) :
    Near s r d A u := by
  refine ⟨hu,fun hd => (ho hd).trans ?_⟩
  have hp := zero_lt_one.trans_le hr
  have he : 1 ≤ d/(r*Real.sqrt s) := (one_le_div (by positivity)).mpr hd
  rw [mul_add]
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le) ?_) le_rfl
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ((norm_nonneg _).trans hu)
  have he' : d/Real.sqrt s = r*(d/(r*Real.sqrt s)) := by field_simp;ring
  rw [he']
  linarith only [mul_nonneg (sub_nonneg.mpr hγ) (sub_nonneg.mpr he)]

theorem full (h : Near s r d A u) (hs : 0 < s) (hr : 1 ≤ r) :
    ‖u‖ ≤ Real.exp 2*A*(Real.exp (-(2*(d/(r*Real.sqrt s)))) + s^20) := by
  have ha := h.nonneg
  rcases le_total (r*Real.sqrt s) d with hd|hd
  · exact (h.outer hd).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha
      (Real.one_le_exp_iff.mpr (by norm_num))) (by positivity))
  have hp := zero_lt_one.trans_le hr
  have he := (div_le_one (by positivity : 0 < r*Real.sqrt s)).mpr hd
  rw [mul_add,mul_right_comm,← Real.exp_add]
  exact h.point.trans ((le_mul_of_one_le_left ha
    (Real.one_le_exp_iff.mpr (by linarith only [he]))).trans (le_add_of_nonneg_right
      (by positivity)))

theorem plain (h : Near s r d A u) (hc : CellBudget s r C) (hd : 0 ≤ d)
    (hn : n ≤ 7) : ‖u‖ ≤ Real.exp 2*A*cellProfile s r d n := by
  have ha := h.nonneg
  have hs := hc.positive
  have hr := zero_lt_one.trans_le hc.large
  refine (h.full hs hc.large).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold cellProfile
  rw [← pow_mul]
  have he : 0 ≤ d/(r*Real.sqrt s) := by positivity
  exact add_le_add (Real.exp_le_exp.mpr (by linarith only [he]))
    (pow_le_pow_of_le_one hs.le hc.small (by omega))

theorem torus_dist (x : UnitTorus) : dist x 0 ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).mpr ?_
  intro i
  change dist (x i) 0 ≤ 1
  rw [dist_zero_right]
  exact (AddCircle.norm_le_half_period (1 : ℝ) (x := x i) one_ne_zero).trans
    (by norm_num : |(1 : ℝ)| / 2 ≤ 1)

theorem weight_cap (x : UnitTorus) (hs : 0 < s) (hu : s ≤ 1) : charWeight s x ≤ 3/s := by
  have he := torus_dist x
  have hd := pow_le_one₀ dist_nonneg he (n:=2)
  have ht := pow_le_one₀ dist_nonneg he (n:=4)
  rw [charWeight,le_div_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
  nlinarith only [ht,mul_le_mul (add_le_add hu hd) hu hs.le (by norm_num : 0 ≤ (1:ℝ)+1)]

theorem exp_weight (x : UnitTorus) (hs : 0 < s) (hr : 1 ≤ r) (hd : dist x 0 ≤ d) :
    charWeight s x ≤ 1024*s*r^4*Real.exp (d/(r*Real.sqrt s)) := by
  have hp := zero_lt_one.trans_le hr
  let y := d/(r*Real.sqrt s)
  have hy : 0 ≤ y := div_nonneg (dist_nonneg.trans hd) (by positivity)
  have he : dist x 0 ≤ 4*Real.exp (y/4)*(r*Real.sqrt s) := by
    refine hd.trans ((div_le_iff₀ (by positivity : 0 < r*Real.sqrt s)).mp ?_)
    change y ≤ _
    linarith only [Real.add_one_le_exp (y/4)]
  have he₄ : dist x 0^4 / s ≤ 256*s*r^4*Real.exp y := by
    rw [div_le_iff₀ hs]
    refine (pow_le_pow_left₀ dist_nonneg he 4).trans_eq ?_
    rw [mul_pow,mul_pow,mul_pow,← Real.exp_nat_mul,
      show Real.sqrt s ^ 4 = s^2 by
        rw [show Real.sqrt s ^ 4 = (Real.sqrt s ^ 2)^2 by ring,Real.sq_sqrt hs.le]]
    push_cast
    ring_nf
  have hm : dist x 0 ^ 2 ≤ s + dist x 0 ^ 4/s := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hs]
    nlinarith only [sq_nonneg (s-dist x 0^2),sq_nonneg s,sq_nonneg (dist x 0^2)]
  have hv : s ≤ s*r^4*Real.exp y :=
    (le_mul_of_one_le_right hs.le (one_le_pow₀ hr)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hy))
  rw [charWeight]
  linarith only [he₄,hm,hv,hs]

theorem weighted (h : Near s r d A u) (hc : CellBudget s r C) (x : UnitTorus)
    (hd : dist x 0 ≤ d) (hn : n ≤ 7) :
    charWeight s x*‖u‖ ≤ Real.exp 2*A*(1024*s*r^4)*cellProfile s r d n := by
  have ha := h.nonneg
  have hs := hc.positive
  have hr := zero_lt_one.trans_le hc.large
  refine (mul_le_mul_of_nonneg_left (h.full hs hc.large)
    (hs.le.trans (char_weight hs x).1)).trans ?_
  rw [mul_left_comm,mul_assoc (Real.exp 2*A) _ (cellProfile s r d n)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [cellProfile,mul_add,mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (exp_weight x hs hc.large hd)
      (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    ring_nf
  refine (mul_le_mul_of_nonneg_right (weight_cap x hs hc.small)
    (by positivity : 0 ≤ s^20)).trans ?_
  rw [← pow_mul,div_mul_eq_mul_div,div_le_iff₀ hs]
  refine le_trans (b:=3*s^(2*n+2)) (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hs.le hc.small (by omega)) (by norm_num)) ?_
  rw [pow_add]
  have hw := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) hc.large)
    (show 0 ≤ s^(2*n)*s^2 by positivity)
  nlinarith only [hw,show 0 ≤ s^(2*n)*s^2 by positivity]
end Near

end Warm

end Critical.Tangent.Cubic
