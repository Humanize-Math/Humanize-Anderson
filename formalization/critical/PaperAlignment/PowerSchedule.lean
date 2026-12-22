import PaperAlignment.PowerEnergy

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenScheduleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment Powers
variable (eP : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}

def allowanceWidth (eP : ℕ) := 4 * (eP+2:ℝ)
def ratioEven (eP : ℕ) := 1 - (allowanceWidth eP)⁻¹
def startEven (eP : ℕ) := 1/(8*(gainCost eP+1)*allowanceWidth eP)
def rampEven (ε : ℝ) (i : ℕ) := ε + startEven eP * ratioEven eP^i

theorem allowanceWidth_gt : 1 < allowanceWidth eP := by
  unfold allowanceWidth
  linarith only [Nat.cast_nonneg (α:=ℝ) eP]

theorem ratioEven_pos : 0 < ratioEven eP :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (allowanceWidth_gt eP))

theorem ratioEven_lt : ratioEven eP < 1 :=
  sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans (allowanceWidth_gt eP)))

theorem ratioEven_pow : 2/3 ≤ ratioEven eP ^ (eP+2) := by
  have hh : -2 ≤ -(allowanceWidth eP)⁻¹ := by
    linarith only [show 0 < 1-(allowanceWidth eP)⁻¹ from ratioEven_pos eP]
  have hi := one_add_mul_le_pow hh (eP+2)
  have he : 1+((eP+2:ℕ):ℝ)*(-(allowanceWidth eP)⁻¹) = 3/4 := by
    unfold allowanceWidth
    push_cast
    field_simp
    ring
  rw [he,←sub_eq_add_neg] at hi
  exact le_trans (by norm_num) hi

theorem startEven_pos : 0 < startEven eP := by
  have hv := zero_lt_one.trans (allowanceWidth_gt eP)
  have hg := gainCost_pos eP
  unfold startEven
  positivity

theorem startEven_small : 2*startEven eP ≤ 1 ∧
    gainCost eP * (startEven eP+startEven eP) ≤ 1/2 ∧
    2*gainCost eP*(allowanceWidth eP*startEven eP) ≤ 1/2 := by
  have hv := allowanceWidth_gt eP
  have hg := gainCost_pos eP
  have h := mul_lt_mul_of_pos_left hv hg
  have hw := zero_lt_one.trans hv
  unfold startEven
  constructor
  · rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  constructor
  · rw [←add_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem rampEven_le (hε : 0 ≤ ε) (i : ℕ) : ε ≤ rampEven eP ε i ∧ 0 < rampEven eP ε i ∧
    rampEven eP ε i ≤ ε + startEven eP := by
  have hp := startEven_pos eP
  have hr := ratioEven_pos eP
  unfold rampEven
  refine ⟨le_add_of_nonneg_right (by positivity),by positivity,add_le_add le_rfl ?_⟩
  exact mul_le_of_le_one_right hp.le (pow_le_one₀ hr.le (ratioEven_lt eP).le)

theorem rampEven_slow (hε : 0 ≤ ε) (i : ℕ) :
    (rampEven eP ε i)^(eP+2) ≤ 3/2*(rampEven eP ε (i+1))^(eP+2) := by
  have hl := (rampEven_le eP hε i).2.1
  have hr := ratioEven_pos eP
  have hm : ratioEven eP * rampEven eP ε i ≤ rampEven eP ε (i+1) := by
    unfold rampEven
    rw [pow_succ]
    linarith only [mul_le_of_le_one_left hε (ratioEven_lt eP).le]
  have hp := pow_le_pow_left₀ (by positivity) hm (eP+2)
  rw [mul_pow] at hp
  linarith only [hp,mul_le_mul_of_nonneg_right (ratioEven_pow eP)
    (show 0 ≤ (rampEven eP ε i)^(eP+2) by positivity)]

theorem rampEven_small (he : ε ≤ startEven eP) (i : ℕ) :
    gainCost eP * rampEven eP ε i ≤ 1/2 := by
  have hi : rampEven eP ε i ≤ startEven eP + startEven eP :=
    add_le_add he (mul_le_of_le_one_right (startEven_pos eP).le
      (pow_le_one₀ (ratioEven_pos eP).le (ratioEven_lt eP).le))
  exact (mul_le_mul_of_nonneg_left hi (gainCost_pos eP).le).trans (startEven_small eP).2.1

theorem rampEven_sum (ε : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, rampEven eP ε i) ≤ n*ε + allowanceWidth eP*startEven eP := by
  have hh : ∑ i ∈ Finset.range n, ratioEven eP^i ≤ allowanceWidth eP := by
    rw [geom_sum_eq (ratioEven_lt eP).ne]
    rw [div_le_iff_of_neg (sub_neg.mpr (ratioEven_lt eP))]
    have hr := ratioEven_pos eP
    have hu : allowanceWidth eP * (ratioEven eP-1) = -1 := by
      unfold ratioEven
      have hv := zero_lt_one.trans (allowanceWidth_gt eP)
      field_simp
    rw [hu]
    linarith only [show 0 ≤ ratioEven eP^n by positivity]
  unfold rampEven
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ←Finset.mul_sum,mul_comm (allowanceWidth eP)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (startEven_pos eP).le)

end Critical.Shield.Spatial.Quartic
