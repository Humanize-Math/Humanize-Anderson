import Critical.TangentThermalEnergyLedger
import Critical.SpatialRestartFourthSync
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentQuadraticEnergyLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Both solutions are estimated by their fourth moment.  The mask is only
charged its square-integral norm, independent of the heat radius. -/
theorem insertion_pair (Q : C(UnitTorus,ℝ)) {Z : ℝ} {a b : UnitTorusL2}
    (ha : Fourth.Cost a Z) (hb : Fourth.Cost b Z) :
    ‖⟪a,s.update i Q b⟫_ℂ‖ ≤ q.setup.M/(τ) * (Spatial.Gate.energy Q * Real.sqrt Z) := by
  let Φ := Sync.heat (s.grid.pos (i+1)) s.rolling_good.2.1.1
  have hp := div_nonneg q.setup.nonneg (s.grid.pos (i+1)).le
  have ha' := Quartic.sync_cost (s.grid.pos (i+1)) s.rolling_good.2.1.1 ha
  have hb' := Quartic.sync_cost (s.grid.pos (i+1)) s.rolling_good.2.1.1 hb
  change ‖⟪a,((q.setup.M/(τ):ℝ):ℂ) • Φ.adjoint (perturbing Q (Φ b))⟫_ℂ‖ ≤ _
  rw [inner_smul_right,ContinuousLinearMap.adjoint_inner_right,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hp,← inner_conj_symm,Complex.norm_conj]
  refine mul_le_mul_of_nonneg_left (hb'.bilinear ha' (extendField Q) (energy_nn Q) ?_) hp
  rw [energy_sq]
  exact le_of_eq (integral_congr_ae (.of_forall fun x => by
    change ‖(Q x:ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]))

theorem soft_pair {h : s.Room w} {π : ℕ → U →L[ℝ] RealTorusL2} {z : ℕ → Ω}
    (hE : h.EnergyBound π l D z) (hS : 0 < S) (hC : 1 ≤ C) (hD : 0 ≤ D)
    {a b : UnitTorusL2} (ha : Fourth.Cost a (C*S^2)) (hb : Fourth.Cost b (C*S^2))
    {u : U} (hu : ‖u‖ ≤ 1) :
    ‖⟪a,h.frozenNoise π l z u b⟫_ℂ‖ ≤ (8*C+l*q.setup.M*C*D)*S := by
  obtain ⟨he,hj,hl'⟩ := hE u hu
  rw [hl' l le_rfl,ContinuousLinearMap.add_apply,inner_add_right,
    ContinuousLinearMap.sum_apply,inner_sum]
  have hc : 0 ≤ C := le_trans zero_le_one hC
  have hw : Real.sqrt (C*S^2) ≤ C*S := by
    rw [Real.sqrt_mul hc,Real.sqrt_sq hS.le]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hc,by nlinarith⟩) hS.le
  rw [add_mul,mul_assoc 8]
  refine (norm_add_le _ _).trans (add_le_add
    ((initial_pair _ _ _ ha hb he).trans (mul_le_mul_of_nonneg_left hw (by norm_num))) ?_)
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _ ∈ Finset.range l, q.setup.M*C*D*S)
  · refine Finset.sum_le_sum fun i hi => ?_
    have hσ := s.grid.pos (i+1)
    refine (insertion_pair (s:=s) (i:=i) _ ha hb).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hj i (Finset.mem_range.mp hi))
      hw (Real.sqrt_nonneg _) (by positivity)) (div_nonneg q.setup.nonneg hσ.le)).trans_eq ?_
    field_simp
    ring
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)
end Board
end Gauge
end Critical.Shield.Method.Vary
