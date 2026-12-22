import Critical.TangentDuoRow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTraceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance duoTraceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoTraceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}

theorem earlier_identity (k : ℕ) (X : Column) (v : Input) (a : ℝ) (r : s.Shot y)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends) (z : Z₀) :
    let q := h.contact hl ht
    let o := h.contact r.bound r.arc
    let f := fun x z => returned q o z (markedSource q x)
    h.terminalLive hl ht v ((b.terminalMotion k X).response l) a p z =
      b.earlierRead k X v a r (f p.1) (f p.2) z -
      changeJet q (b.earlierJet k X v a (s.grid.firstFace y))
        (b.earlierJet k X v a l) p z := by
  intro q o f
  refine Eq.trans (Shot.entry q z v.2.1 (b.earlierJet k X v a l z)
    (markedSource q p.1) (markedSource q p.2)).symm ?_
  exact Shot.restart q o z (q.principal.trans o.principal.symm) v.2.1
    (b.earlierJet k X v a l z) (b.earlierJet k X v a (s.grid.firstFace y) z)
    (markedSource q p.1) (markedSource q p.2)

variable {b}

theorem EarlierSize.total (hV : b.EarlierSize k X v a H c) (hi : i ≤ s.grid.k) :
    ∃ Y : Z₀ → ℝ, Bound ν₀ 128 Y (3*Real.exp (c*A)*H) ∧
      ∀ᵐ z ∂ν₀, ‖Trajectory.Body.kinetic v.2.1‖ + ‖b.earlierJet k X v a i z‖ ≤ Y z := by
  let L := Real.exp (c*A)*H
  have hh : ‖Trajectory.Body.kinetic v.2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans hV.1)))
  have hp := (norm_nonneg _).trans hh
  obtain ⟨Y,hY,hy⟩ := hV.2 i hi
  refine ⟨fun z => L+Y z,((Bound.constant (x:=L) (Real.norm_of_nonneg hp).le).add hY
    (by decide)).mono (by unfold L;linarith),?_⟩
  filter_upwards [hy] with z hz
  exact add_le_add hh hz

theorem EarlierSize.cross (hV : b.EarlierSize k X v a H c) (r : s.Shot y)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    {D γ : ℝ} (hg : 0 < γ) (hμ : μ ≤ ν₀)
    {F G F' G' : Z₀ → H₀}
    (hF : ∀ᵐ z ∂μ, ‖F' z‖ ≤ D*A/(h.contact r.bound r.arc).S^2 ∧
      ‖F z-F' z‖ ≤ D*A/(h.contact r.bound r.arc).S^2*Real.exp (-(γ*A^2)))
    (hG : ∀ᵐ z ∂μ, ‖G' z‖ ≤ D*A/(h.contact r.bound r.arc).S^2 ∧
      ‖G z-G' z‖ ≤ D*A/(h.contact r.bound r.arc).S^2*Real.exp (-(γ*A^2))) :
    Capped μ 128 (fun z => b.earlierRead k X v a r F G z - b.earlierRead k X v a r F' G' z)
      (crossFee A c D γ (h.contact r.bound r.arc).S*H) := by
  let o := h.contact r.bound r.arc
  have hp := hr.2.2 h r.bound r.arc
  have ht : o.S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-y))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hp.start
  obtain ⟨Y,hY,hy⟩ := hV.total r.bound
  rw [crossFee,mul_assoc _ (3*Real.exp (c*A))]
  refine (hY.capped.mono_measure hμ).weighted (by positivity) ?_
  filter_upwards [hF,hG,ae_mono hμ hy] with z hf hj hz
  have hu : ‖o.G z‖ ≤ Real.exp A :=
    (o.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      (h.observation_time r.bound r.arc) q.beta.le).trans hβ)
  refine (Shot.patch_bridge o z v.2.1 (b.earlierJet k X v a (s.grid.firstFace y) z)
    (b.earlierMark k X v a r z) rfl hf.1 hj.1 hf.2 hj.2
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (Real.one_le_exp_iff.mpr s.pos.le) hu (hp.bare z) ht hz).trans ?_
  rw [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
