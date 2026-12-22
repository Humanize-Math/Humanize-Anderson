import Critical.TransitArcGreenComm

noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcGreenScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L K : ℝ} {f k : UnitTorusL2}
  {u v : UnitTorusDomain}

def comparisonCost (C K D : ℝ) := 2*D^2+2*K*((C+2)*D)^2

theorem comparisonCost_nn {D : ℝ} (C : ℝ) (hk : 0 ≤ K) :
    0 ≤ comparisonCost C K D := by unfold comparisonCost; positivity

/-- All lengths are in observation units. At collar scale t the two
local norms are O(x^12), and the scale lies between x^20 and x^12. -/
theorem normalize_comparison {x s D a b c e Y : ℝ}
    (hx : 0 < x) (hs : 0 < s) (hc : 0 ≤ C) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (ht : x^20*s ≤ t) (ht' : t ≤ x^12*s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ c) (hv : 0 ≤ e)
    (ha' : a ≤ D/s^2) (hb' : b ≤ D/s^2)
    (hu' : c ≤ D*x^12/s) (hv' : e ≤ D*x^12/s)
    (hh : t*Y ≤ t*(a*e+c*b) + 2*K*(t*a+(C+1)*c)*(t*b+(C+1)*e)) :
    Y ≤ comparisonCost C K D * x^4/s^3 := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have nn := comparisonCost_nn (D:=D) C hk
  have hg (a c : ℝ) (ha : 0 ≤ a) (ha' : a ≤ D/s^2) (hu' : c ≤ D*x^12/s) :
      t*a+(C+1)*c ≤ (C+2)*D*x^12/s := by
    refine (add_le_add (mul_le_mul ht' ha' ha (by positivity))
      (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ C+1))).trans_eq ?_
    field_simp
    ring
  refine le_of_mul_le_mul_left (hh.trans ?_) hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity :
    0 ≤ comparisonCost C K D * x^4/s^3))
  refine (add_le_add (mul_le_mul ht' (add_le_add
    (mul_le_mul ha' hv' hv (by positivity)) (mul_le_mul hu' hb' hb (by positivity)))
    (by positivity) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (hg a c ha ha' hu') (by positivity : 0 ≤ 2*K))
      (hg b e hb hb' hv') (by positivity) (by positivity))).trans_eq ?_
  unfold comparisonCost
  field_simp
  ring

end Critical.Collar
