import Critical.TangentThermalEnergyCell
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalEnergyLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
open scoped ContinuousMap
namespace Board
variable {C : ℝ} {i l : ℕ}

open Room Spatial Spatial.Gate
local notation "τ" => s.grid.t (i+1)
local notation "ν" => (volume : Measure UnitTorus)
variable {S G : ℝ} {D : ℝ}


variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
theorem ledger_pair {h : s.Room w} {π : ℕ → U →L[ℝ] RealTorusL2} {z : ℕ → Ω}
    (hE : h.EnergyBound π l D z) (hl : l ≤ s.grid.k)
    (hn : (⌊A⌋₊:ℝ) ≤ A) (h₁ : 1 ≤ (⌊A⌋₊:ℝ))
    (hS : 0 < S) (ht : s.grid.t l ≤ S) (hC : 1 ≤ C)
    {a b : UnitTorusL2}
    (ha : Spatial.Fourth.Charge a s.startTime S A C S)
    (hb : Spatial.Fourth.Charge b s.startTime S A C S)
    (hκ : ‖a‖ ≤ G*S) {u : U} (hu : ‖u‖ ≤ 1) :
    ‖⟪a,h.frozenNoise π l z u b⟫_ℂ‖ ≤ (8*C+l*G*q.setup.M*C*D)*S := by
  obtain ⟨he,hj,hl'⟩ := hE u hu
  rw [hl' l le_rfl,ContinuousLinearMap.add_apply,inner_add_right,
    ContinuousLinearMap.sum_apply,inner_sum]
  have hc : 0 ≤ C := le_trans zero_le_one hC
  have hw : 8 * Real.sqrt (C*S^2) ≤ 8*C*S := by
    rw [Real.sqrt_mul hc,Real.sqrt_sq hS.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨hc,by nlinarith⟩) hS.le) (by norm_num)
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((initial_pair _ _ _ ha.power hb.power he).trans hw) ?_)
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _ ∈ Finset.range l, (G*S)*(q.setup.M*C*D))
  · refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hσ := s.grid.pos (i+1)
    have h' : s.grid.t (i+1)/(⌊A⌋₊:ℝ)^2 ≤ 1 := (div_le_self hσ.le
      (one_le_pow₀ h₁)).trans (s.grid.unit _ (hi'.trans_le hl))
    have hU := hb.smooth hσ s.rolling_good.2.1.1 h' hn
      (s.grid.first _ (hi'.trans_le hl)) ((s.grid.increasing hi' hl).trans ht)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul hκ (applied_mark _ _ hc (hj i hi') hU) (norm_nonneg _)
        ((norm_nonneg _).trans hκ))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
