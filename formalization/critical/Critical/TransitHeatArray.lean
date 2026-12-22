import Critical.TransitHeatWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatArrayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Backheat
open Finset


variable {Y I : Type} [MeasurableSpace Y] {μ : Measure Y} {D E : ℝ} {a b : Y → ℝ}

theorem bill_const [IsFiniteMeasure μ] (r : ℝ) :
    Cost μ (fun _ => r^2) (r*Real.sqrt (μ.real Set.univ)) := by
  refine ⟨integrable_const _,?_⟩
  rw [integral_const,smul_eq_mul,mul_pow,Real.sq_sqrt measureReal_nonneg,mul_comm]

theorem bill_scale (h : Cost μ a D) (r : ℝ) : Cost μ (fun z => r^2*a z) (r*D) := by
  refine ⟨h.1.const_mul _,?_⟩
  rw [integral_const_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)

theorem bill_add (ha : Cost μ a D) (hb : Cost μ b E) (hd : 0 ≤ D) (he : 0 ≤ E) :
    Cost μ (fun z => a z+b z) (D+E) := by
  refine ⟨ha.1.add hb.1,?_⟩
  rw [integral_add ha.1 hb.1]
  linarith only [ha.2,hb.2,mul_nonneg hd he]

theorem bill_sum [Fintype I] {a : I → Y → ℝ} (h : ∀ i, Cost μ (a i) D) :
    Cost μ (fun z => ∑ i, a i z) ((Fintype.card I:ℝ)*D) := by
  have hh (i : I) (_hi : i ∈ (Finset.univ : Finset I)) := (h i).1
  refine ⟨integrable_finset_sum Finset.univ hh,?_⟩
  rw [integral_finset_sum _ hh]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hc : Fintype.card I ≤ (Fintype.card I)^2 := Nat.le_self_pow (by decide) _
  exact_mod_cast hc

/-- Selection may depend on the sample. No measurability of a minimizer is needed. -/
theorem finite_bill [Fintype I] {a : I → Y → ℝ} {V : Y → ℝ}
    (h : ∀ i, Cost μ (a i) D) (hn : ∀ i z, 0 ≤ a i z)
    (hv : ∀ᵐ z ∂μ, ∃ i, V z ≤ a i z) :
    ∃ G : Y → ℝ, (∀ z, 0 ≤ G z) ∧ Cost μ G ((Fintype.card I:ℝ)*D) ∧
      ∀ᵐ z ∂μ, V z ≤ G z := by
  refine ⟨fun z => ∑ i, a i z,fun z => Finset.sum_nonneg fun i _ => hn i z,bill_sum h,?_⟩
  filter_upwards [hv] with z hz
  obtain ⟨i,hi⟩ := hz
  exact hi.trans (Finset.single_le_sum (fun j _ => hn j z) (Finset.mem_univ i))

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
