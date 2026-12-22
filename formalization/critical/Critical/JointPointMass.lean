import Critical.JointPointShift
import Critical.AlarmGain
import Critical.AlarmDiagonalTail
import Critical.AlarmFaults

/-! The variance needed in the linear Chernoff estimate is paid for
by the unweighted two-point integral at the cut, with no asymptotic
variance formula. Earlier activation prices follow from prior safety. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force RealAxis.HeatSymbol

theorem AdmissibleRecord.strength (he : AdmissibleRecord W φ q m L B J a) :
    a.i.strength ≤ 2*Real.pi := by
  obtain ⟨_,p,_,_,_,_,_,_,_,_,rfl⟩ := he
  exact p.size.strength

theorem LowOrders.variance (he : AdmissibleRecord W φ q m L B J a)
    {j : ℕ} {x : ℝ} (h : LowOrders a P j x (coupling a.i.strength a.i.ε) rates)
    (k : Kernel (supply P) (courseField a j x) (peeling x)) :
    ProbabilityTheory.variance (Kernel.constant (courseField a j x)) (supply P) ≤
      (rates.L*(2*Real.pi)^2/2)/a.i.length := by
  let V := courseField a j x
  have hm : Measurable (tensor (I := Fin 2) (supply P) V x) :=
    measurable_physicalHeatCumulant (supply P) (peeling x) _ (fun _ => k.meas)
  have hi : Integrable (tensor (I := Fin 2) (supply P) V x) :=
    (integrable_const k.cost).mono' hm.aestronglyMeasurable (.of_forall k.bound_all)
  have hh := physicalRelativeCumulant_two_integral_eq_full (supply P) (peeling x)
    (fun _ => V) coarseCovarianceOrder hi k.stationary
  have h₀ : (ProbabilityTheory.variance (Kernel.constant V) (supply P) : ℂ) =
      ∫ z, tensor (I := Fin 2) (supply P) V x z := k.mass.symm.trans hh
  have hnorm := norm_integral_le_integral_norm (μ := (volume : Measure (Ends (Fin 2)))) (tensor (I := Fin 2) (supply P) V x)
  rw [← h₀,Complex.norm_real,Real.norm_of_nonneg (variance_nonneg _ _)] at hnorm
  refine (hnorm.trans h.pair).trans ?_
  have hL : 0 ≤ rates.L := zero_le_one.trans rates.large
  have hg : coupling a.i.strength a.i.ε = a.i.strength/Real.sqrt a.i.length := rfl
  rw [hg,div_pow,Real.sq_sqrt a.i.length_pos.le]
  have hu := pow_le_pow_left₀ a.i.coupling_pos.le he.strength 2
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hu a.i.length_pos.le) hL)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem priorSafe.exponential (he : AdmissibleRecord W φ q m L B J a)
    {j : ℕ} (hj : j ≤ a.r.k) (hs : priorSafe a P j) :
    ∀ l < j, ∀ b, (law P : Measure (Space Ω)).real (a.site l b).event ≤
      Real.exp (-(β/2)*a.i.length) := by
  intro l hl b
  refine ((hs l hl).safe b).trans ?_
  change Seed.deviation (a.site l b).i (a.site l b).x (a.site l b).τ
    ((a.site l b).r.t ((a.site l b).j+1)) ≤ _
  rw [← (a.site l b).price]
  have h₀ : β/3 ≤ (a.site l b).margin :=
    (he.origin.regular.margin _ (hl.trans_le hj)).1
  have ht : -(Alarm.rate (a.site l b).margin) ≤ -(β/2) := by
    unfold Alarm.rate
    linarith only [h₀,q.setup.beta]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht a.i.length_pos.le)

theorem arc_interval {j : ℕ} (hj : j < a.r.k) {x : ℝ} (hx : x ∈ a.r.arc j) :
    a.r.t j ≤ (Real.exp x)^2 ∧ (Real.exp x)^2 ≤ a.r.t (j+1) := by
  have h (k : ℕ) (hk : k ≤ a.r.k) : (Real.exp (a.r.logPoint k))^2 = a.r.t k := by
    rw [Mesh.logPoint,min_eq_left hk,Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _)),
      Real.sq_sqrt (a.r.pos _).le]
  rw [← h _ hj.le,← h _ hj]
  exact ⟨pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx.1) _,
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx.2) _⟩

end Critical.Shield.Method
