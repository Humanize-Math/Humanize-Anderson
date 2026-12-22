import Critical.TangentFlowGuardColumn
import Critical.TangentFlowJumpBall
import Critical.AnnulusEvenCore


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowGuardCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary (kineticJet kineticJet_repr)
open Shield.Alarm.Mass (green_repr norm_heat heat_cont radius_deriv)
open Trajectory.Body (G kinetic cube)
local notation "State" => Trajectory.Body

open Even
variable {U M : Ω → Op} {Q L : ℝ} {v : State} {E : Set Ω}
  [IsProbabilityMeasure μ]

theorem ColumnBounds.capped (h : ColumnBounds a t U Q) (ha : Active a t U)
    (hu : Bound μ 2 (E.indicator M) L) (v : State) (i j : I) :
    Capped μ 2 (readings a U v E M t i j).tangent
      ((Q^10*‖kinetic v‖ + Q^2*L)*spread (radiusTime t) i j) := by
  let c := Q^10*‖kinetic v‖
  have hc : 0 ≤ c := by unfold c;positivity
  have hp : 0 ≤ spread (radiusTime t) i j := mul_nonneg
    (planeFee_pos (pos t).le i).le (planeFee_pos (pos t).le j).le
  have h₀ : Bound μ 2 (fun _ => c) c :=
    Bound.constant (Real.norm_of_nonneg hc).le
  have h₁ := hu.norm.scale (Q^2)
  rw [Real.norm_of_nonneg (sq_nonneg _)] at h₁
  have h₂ := (h₀.add h₁ (by decide)).scale (spread (radiusTime t) i j)
  rw [Real.norm_of_nonneg hp,mul_comm (spread _ _ _)] at h₂
  refine ⟨_,h₂,.of_forall fun z => ?_⟩
  change ‖⟪wave a U t z (e i),E.indicator (fun x =>
    drive a v (M x) t (analytic a U t x) j) z⟫_ℂ‖ ≤
    spread (radiusTime t) i j * (c + Q^2*‖E.indicator M z‖)
  by_cases he : z ∈ E
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem he,mul_comm]
    exact h.mark ha z i j v (M z)
  rw [Set.indicator_of_not_mem he,inner_zero_right,norm_zero]
  positivity

theorem discarded_cost {F : Type*} [NormedAddCommGroup F] {f : Ω → F} {S : Set Ω}
    (h : Capped μ 2 f L) (hS : MeasurableSet S) :
    Capped μ 1 (S.indicator f) (Real.sqrt (μ.real S) * L) := by
  obtain ⟨Y,hY,he⟩ := h
  have ha := hY.mono_measure (Measure.restrict_le_self (s:=S))
  have hb : MemLp (fun z => ‖Y z‖) 2 (μ.restrict S) := by simpa using ha.norm.mem
  have hd : MemLp (fun _ => (1:ℝ)) 2 (μ.restrict S) := memLp_const _
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun _ => (1:ℝ)) (g:=fun t => ‖Y t‖)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
      (by simpa using hd) (by simpa using hb)
  simp only [one_mul,Real.rpow_two,one_pow,integral_const,smul_eq_mul,mul_one,
    ← Real.sqrt_eq_rpow,Measure.real,Measure.restrict_apply_univ] at ht
  have hh : Bound (μ.restrict S) 1 (fun z => ‖Y z‖) (Real.sqrt (μ.real S)*L) := by
    refine Bound.of_moment (by decide) (mul_nonneg (Real.sqrt_nonneg _) hY.pos)
      ha.measured.norm ?_ ?_
    · simp only [pow_one,Real.norm_of_nonneg (norm_nonneg _)]
      exact hb.integrable (by norm_num)
    simp only [pow_one,Real.norm_of_nonneg (norm_nonneg _)]
    exact ht.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨hY.pos,ha.moment (by decide)⟩) (Real.sqrt_nonneg _))
  refine ⟨_,hh.indicator hS,he.mono fun z hz => ?_⟩
  by_cases hs : z ∈ S
  · rw [Set.indicator_of_mem hs,Set.indicator_of_mem hs,Real.norm_eq_abs]
    exact hz.trans (le_abs_self _)
  rw [Set.indicator_of_not_mem hs,Set.indicator_of_not_mem hs,norm_zero]

end Critical.Tangent.Cubic
