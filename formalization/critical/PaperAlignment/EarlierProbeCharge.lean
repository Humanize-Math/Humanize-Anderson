import PaperAlignment.EarlierProbeGate
import PaperAlignment.EarlierProbePrefix

/-! Initial charge on a finite active set. The only required size is that of each undifferenced input. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierProbeChargeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}





variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))




variable {F c ξ U₀ : ℝ} {d}



variable {V : Input} {γ η Z E K' : ℝ} {e}

theorem earlier_initial_charge (p : (h₀).ProbeWindow (obs) x z z' U₀ K' C γ η)
    (g : d.RateGates e x z z' U₀ K F G L c ξ)
    (hγ : 0 ≤ γ) (hK : 0 ≤ K') (hC : 0 ≤ C) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hR : Real.exp y ≤ R) (hU : 1200^n*R ≤ U₀) (hA : 1200^n*R ≤ A^3*Real.exp y)
    (hη : η ≤ E) (he : Real.exp (-(γ*(R/Real.exp y))) ≤ E)
    (hc : 1/c ≤ E) (hF : Real.exp (-ξ*A) ≤ s.startTime*E)
    (hT : EarlierOn x U₀ ((h₀).initialJet V s.surface z' - (h₀).initialJet V s.surface z) 0)
    (hH : H.card ≤ n)
    (h : simultaneousCharges s x y (Finset.Ico 0 (obs)) H (d.firstInsert V z) (d.firstInsert V z'))
    (hZ : 0 ≤ Z)
    (hS : ∀ j < s.grid.firstFace y,
      let T := (h₀).jet V s.surface j z
      let T' := (h₀).jet V s.surface j z'
      earlierSlopePrice s j V T T' K' C ≤ Z*s.grid.t (j+1) ∧
        earlierFormFee s j V T ≤ Z ∧ earlierFormFee s j V T' ≤ Z) :
    d.firstCharge x R y z z' V ≤
      (1+n*earlierMultiplier q.setup.M G L C)^n*(Z*E) := by
  let I := Finset.Ico 0 (obs) ∩ H
  let a := fun j R => earlierWeight s x R j (d.firstInsert V z j) (d.firstInsert V z' j)
  let U := min U₀ (A^3*Real.exp y)
  have he' := (Real.exp_pos _).le.trans he
  have hm := q.setup.nonneg
  have hr := Real.exp_pos y
  have hr' := hr.trans_le hR
  have hh : R ≤ A^3*Real.exp y :=
    (le_mul_of_one_le_left hr'.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1200))).trans hA
  have hi : I.card ≤ n := (Finset.card_le_card Finset.inter_subset_right).trans hH
  unfold firstCharge
  rw [h R hh]
  refine (le_add_of_nonneg_left (mul_nonneg hZ he')).trans (earlier_probe_iteration
    (a:=a) (U:=U) hi hr' (by positivity) (by unfold earlierMultiplier; positivity)
    ?_ (le_refl R) (le_min hU hA))
  intro j hj S hS₀ hS₁
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp hS₁
  have hj' := (Finset.mem_Ico.mp (Finset.mem_inter.mp hj).1).2
  have ht : EarlierOn x (1200*S)
      ((h₀).initialJet V s.surface z' - (h₀).initialJet V s.surface z) 0 := by
    intro v hv
    apply hT v
    filter_upwards [hv] with u hu
    exact fun hn => hu fun ha => hn (Metric.closedBall_subset_closedBall
      (show 1200*S/5 ≤ U₀/5 by linarith only [hu₁]) ha)
  have hp := earlier_jet_prefix h hj'.le hu₂ ht
  have hg := hS j hj'
  exact earlier_gate_step p g hj' hγ hK hC (hR.trans hS₀)
    (by linarith only [hu₁,hS₀,hr']) hη
    ((Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hS₀ hr.le) hγ))).trans he)
    hc hF innerCharge_nonneg hp hg.1 hg.2.1 hg.2.2

#print axioms earlier_initial_charge
end Board
end Gauge
end Critical.Shield.Method.Vary