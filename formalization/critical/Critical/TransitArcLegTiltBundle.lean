import Critical.TransitArcLegTiltMotion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance legTiltBundleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

namespace Room

variable (h : s.Room w)
local instance legTiltBundleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legTiltBundleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {α β₀ : ℝ} {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


open LinearFlow.Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time

structure CloseBundle (s : Gauge W φ m B A) (j : ℕ) (x : State)
    (t : ℝ) (a : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator) (N ξ σ C α : ℝ) where
  Γ : Type
  I : Type
  [meas : MeasurableSpace Γ]
  home : s.Room (-A,x,0)
  d : home.RawMotion j Γ I
  a₀ : Coordinates.Kinetic
  hx : ‖a₀‖ ≤ 1/8
  hn : ‖a₀‖ ≤ 1/32
  ht : 0 < t/512
  initial : ∀ ha : ‖a‖ ≤ 1/8, CloseColumn s j x ht hx ha N ξ C α
  plain : ∀ u ∈ Ioo (0:ℝ) 1, ∀ hv : ‖line a u‖ ≤ 1/8,
    CloseColumn s j x ht hx hv N ξ C α
  response : CloseMotion d ht a Y σ N ξ C α

attribute [local instance] CloseBundle.meas

theorem CloseBundle.kernels
    (h : CloseBundle s (s.grid.firstFace y) x (τ (-y)) a Y N ξ σ C α) (hz : ‖a‖ ≤ 1/32)
    (hwin : SourceWindow s) (g : s.Shot y)
    (ha : LinearFlow.Meter.Safe (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a (τ (-y)/(β/2)))
    (q₀ : KernelReader W Y) (hf : FlatWindow κ ξ N)
    (ht : τ (-y) ≤ 1) (hπ : 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1)
    (href : ReferenceWindow (β/2) heatCost β₀ N) (hk : α ≤ β₀)
    (hc : 1 ≤ C) (hm : N ≤ A) (hw : StripWindow C α ξ κ N) (hs : 0 ≤ σ) :
    Nonempty (Shot.KernelTests s (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a L₀ Y N ξ σ) := by
  have hp := RealAxis.HeatSymbol.time_pos (-y)
  have hu := Real.sqrt_pos.mpr hp
  obtain ⟨p⟩ := Seed.cover hu
  have hv : ∀ z, Decay.Prepared ((s.gridPhase (s.grid.firstFace y) x).V z)
      (Real.sqrt (τ (-y))) heatCost := by
    intro z
    rw [h.home.gridPhase_eq]
    intro ψ k hψ hk
    exact h.home.prior_prepared g.bound g.arc hu (Real.sq_sqrt hp.le).symm z hψ hk
  have hh : 0 < κ ∧ 0 < legLimit ξ N := by
    obtain ⟨_,_,_,_,he,hf,hs,_⟩ := hw
    exact ⟨he.positive,by linarith only [hf.scale,hs]⟩
  refine h.home.twin_tests g.bound h.d hwin.1 (hwin.2 h.home _ g.bound) ha h.hx q₀
    hh.1 hf hh.2.le hh.2 le_rfl le_rfl ?_ ?_ (h.response.twins g.bound hwin ha q₀ hz ht hπ hs hw p)
  · exact CloseColumn.twins h.home g.bound h.hn ha.origin hz (h.initial _) ht hπ hv href hk hc hm hw p
  intro u h₀
  have he : ‖line a u‖ ≤ 1/32 := by
    rw [line,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h₀.2.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h₀.1.le)).trans hz
  exact CloseColumn.twins h.home g.bound h.hn (ha u (Ioo_subset_Icc_self h₀)) he (h.plain u h₀ _)
    ht hπ hv href hk hc hm hw p

end Room
end Gauge
end Critical.Shield.Method.Vary
