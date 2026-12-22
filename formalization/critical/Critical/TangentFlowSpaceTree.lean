import Critical.TangentFlowSpaceScale


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceTreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpaceTreeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

/-! Each added slot costs two integrations. The first is pinned only
temporarily and its first endpoint is integrated last. -/
def legs (x : UnitTorus) (p : Ends) := dist x p.1 + dist x p.2

theorem legs_pos (x : UnitTorus) (p : Ends) : 0 ≤ legs x p :=
  add_nonneg dist_nonneg dist_nonneg

theorem profile_legs (s r d : ℝ) (x : UnitTorus) (n : ℕ) (p : Ends) :
    cellProfile s r (d+legs x p) (n+2) ≤ cellProfile s r d n * fan s r x p :=
  (profile_split _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (profile_split s r _ _ 1 1) (profile_pos _ _ _ _).le)

namespace CellBudget
variable {Y : Ends → ℝ≥0∞}
theorem sum_cell (h : CellBudget s r C) (ha : 0 ≤ A)
    (hy : ∀ p : Ends, Y p ≤ ENNReal.ofReal (A*cell s r p.1 p.2)) :
    (∫⁻ p, Y p ∂ν) ≤ ENNReal.ofReal (A*(C*s^2)) := by
  refine (lintegral_mono hy).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    (((cell_cont s r).integrable_of_hasCompactSupport (μ:=ν)
      (HasCompactSupport.of_compactSpace _)).const_mul A)
    (.of_forall fun p => mul_nonneg ha (cell_pos _ _ _ _).le),integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.first_price ha)

theorem sum_fan (h : CellBudget s r C) (ha : 0 ≤ A) (d : ℝ) (n : ℕ) (x : UnitTorus)
    (hy : ∀ p, Y p ≤ ENNReal.ofReal (A*cellProfile s r (d+legs x p) (n+2))) :
    (∫⁻ p, Y p ∂ν) ≤ ENNReal.ofReal (A*(C*s^2)^2*cellProfile s r d n) := by
  let L := A*cellProfile s r d n
  have hp : 0 ≤ L := mul_nonneg ha (profile_pos _ _ _ _).le
  have ht (p : Ends) : Y p ≤ ENNReal.ofReal (L*fan s r x p) := by
    refine (hy p).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold L
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (profile_legs _ _ _ _ _ _) ha
  refine (lintegral_mono ht).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((fan_int s r x).const_mul L)
    (.of_forall fun p => mul_nonneg hp (fan_pos _ _ _ _).le),integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (h.fan_price x) hp).trans_eq ?_)
  unfold L
  ring

theorem sum_weighted (h : CellBudget s r C) (ha : 0 ≤ A)
    {F : Ends → ℝ} (hf : ∀ p, 0 ≤ F p)
    (hy : ∀ p, F p ≤ A*cell s r p.1 p.2) :
    (∫ p, F p ∂ν) ≤ A*(C*s^2) := by
  refine (integral_mono_of_nonneg (.of_forall hf)
    (((cell_cont s r).integrable_of_hasCompactSupport (μ:=ν)
      (HasCompactSupport.of_compactSpace _)).const_mul A) (.of_forall hy)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.first_price ha

theorem sum_double (h : CellBudget s r C) (ha : 0 ≤ A)
    {F : Ends × Ends → ℝ} (hf : ∀ p, 0 ≤ F p)
    (hy : ∀ p, F p ≤ A*cellProfile s r (dist p.1.1 p.1.2 + legs p.1.1 p.2) 3) :
    (∫ p, F p ∂((ν).prod (ν))) ≤ A*(C*s^2)^3 := by
  let V (p : Ends × Ends) := A*cell s r p.1.1 p.1.2*fan s r p.1.1 p.2
  have hv : Continuous V := by unfold V fan cell cellProfile;fun_prop
  have hi := hv.integrable_of_hasCompactSupport (μ:=(ν).prod (ν))
    (HasCompactSupport.of_compactSpace _)
  have he (p : Ends × Ends) : F p ≤ V p := by
    refine (hy p).trans ?_
    unfold V
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (profile_legs s r _ _ 1 _) ha
  refine (integral_mono_of_nonneg (.of_forall hf) hi (.of_forall he)).trans ?_
  rw [integral_prod _ hi]
  refine le_trans (h.sum_weighted (F:=fun p => ∫ z, V (p,z) ∂ν)
    (show 0 ≤ A*(C*s^2)^2 by positivity) (fun p => integral_nonneg (fun z =>
      mul_nonneg (mul_nonneg ha (cell_pos _ _ _ _).le) (fan_pos _ _ _ _).le)) ?_) (le_of_eq ?_)
  · intro p
    dsimp only [V]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.fan_price _)
      (mul_nonneg ha (cell_pos _ _ _ _).le)).trans_eq (by ring)
  ring

end CellBudget

end Warm

end Critical.Tangent.Cubic
