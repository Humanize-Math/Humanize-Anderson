import PaperAlignment.PowerCrudeOutput
import Critical.AnnulusFrozenVectorJoint
import Critical.AnnulusFrozenSandwich
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jointMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 225000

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
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance jointMaskMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance jointMaskBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


open Even.Pieces Alarm.OffBall.Collar

local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j
local notation "τ" => s.grid.t (j+1)
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "r₀" => Real.sqrt τ

open private decision_continuous from Critical.TransitFrozenIntegral
private theorem pc_pair_meas {Z U : Type} [MeasurableSpace Z] [MeasurableSpace U] (F : U → U → ℝ)
    (hf : Measurable (fun p : U × U => F p.1 p.2))
    (f g : Z → U) (hu : Measurable f) (hv : Measurable g) :
    Measurable (fun x => F (f x) (g x)) :=
  hf.comp (hu.prodMk hv)

private theorem pc_decision_meas {Z : Type} [MeasurableSpace Z] {n : ℕ} [NeZero n] (H : ℝ)
    (f g : Z → Fin n → ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => fderiv ℝ (first H) (score (f x)) (fderiv ℝ score (f x) (g x))) :=
  pc_pair_meas (fun u v => fderiv ℝ (first H) (score u) (fderiv ℝ score u v))
    (decision_continuous H).measurable f g hf hg

private theorem pc_curried {Z X U : Type} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace U]
    (F : Z → U → ℝ) (hF : Measurable (fun z : Z × U => F z.1 z.2)) {u : X → Z}
    (hu : Measurable u) : Measurable (fun z : X × U => F (u z.1) z.2) :=
  hF.comp ((hu.comp measurable_fst).prodMk measurable_snd)

private theorem pc_joint_read {Z X : Type} [MeasurableSpace Z] [MeasurableSpace X] (b : Sample Z)
    {u : X → Z} (hu : Measurable u) (a : RealAxis.HeatSymbol) (t r : ℝ) (p : Probes) :
    Measurable (fun x : X × UnitTorus => fun i =>
      Critical.Shield.Local.reading a (b.A (u x.1)) t (testing r x.2) (p.p i x.2)) :=
  measurable_pi_lambda _ fun i =>
    pc_curried (fun z y => Critical.Shield.Local.reading a (b.A z) t (testing r y) (p.p i y))
      (Critical.Shield.Local.measurable b a t r _ (p.measurable i)) hu

theorem rate_joint (hj : j < s.grid.k) (v : Input) {V : (ℕ → Ω) → Operator}
    (hm : StronglyMeasurable V) :
    Measurable fun p : (ℕ → Ω) × UnitTorus => h.frozenOutputRate j p.1 v (V p.1) p.2 :=
  pc_decision_meas m.H (fun p : (ℕ → Ω) × UnitTorus => h.frozenVector j p.1 p.2)
    (fun p => h.frozenVectorRate j p.1 v (V p.1) p.2)
    (pc_joint_read (h.frozenStage j) (restore_measurable W) (decisionMatrix) τ
      (m.C*(⌊A⌋₊:ℝ)*(r₀)) (m.probes (r₀))) (h.frozen_vector_joint hj v hm)

end Room
end Gauge
end Critical.Shield.Method.Vary
end
