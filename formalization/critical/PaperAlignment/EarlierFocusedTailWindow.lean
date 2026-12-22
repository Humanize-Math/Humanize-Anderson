import PaperAlignment.EarlierFocusedEnvelope
import PaperAlignment.EarlierFocusedTail

/-! Uniform tail payment at every cutoff of the actual response. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedTailWindowUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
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


theorem earlier_focus_tail_window (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (e : s.Shot y) (hr : Regime C N θ)
    (ho : Room.WindowResponse d.room.self_of_nhds (d.motion hi X).response (d.motion hi X).off)
    (h : d.ThermalReserve 256) {H₁ δ : ℝ}
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H₁) (hs : scaling w A (r₀) X ≤ H₁)
    (hξ : historyExponent m + K + 80 ≤ ξ)
    (hA : 10 ≤ A) (hn : 4*q.setup.loss.K ≤ A)
    (ht : focusTailRate q A δ ξ s.startTime ≤ 3*Real.exp ((13-ξ)*A)) :
    ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ 128 U (Real.exp (-K*A)*H₁) ∧
      ∀ᵐ z ∂ν₀, 0 ≤ U z ∧ (z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
        d.focusTail hi X z δ ξ j ≤ U z/scaling w A (r₀) X) := by
  let t := focusTailRate q A δ ξ s.startTime
  have hc := earlier_jet_coeff_nn q (le_refl 0) (le_refl 0)
  have he := s.startTime_pos
  have ht' : 0 ≤ t := by unfold t focusTailRate; positivity
  have hH := (norm_nonneg _).trans hv
  obtain ⟨U,hU,hu⟩ := d.earlier_focus_envelope hi X h hv hs
  have hn' : (s.grid.k:ℝ)+1 ≤ Real.exp A := by
    refine (add_le_add s.grid.count le_rfl).trans ?_
    have he := Real.add_one_le_exp (A/2)
    rw [show A = A/2+A/2 by ring,Real.exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by linarith only [hA]) he)
    linarith only [mul_le_mul_of_nonneg_right hn s.pos.le,s.pos]
  have hB := ((Bound.constant (μ:=ν₀) (p:=128) (x:=H₁) (Real.norm_of_nonneg hH).le).add
    hU (by decide)).scale t
  rw [Real.norm_of_nonneg ht'] at hB
  refine ⟨_,hB.mono (earlier_focus_tail_pay hA hn' (historyExponent_nonneg m) hH hξ ht' ht),?_⟩
  have hm := d.room.self_of_nhds.safe_meas e.bound
  filter_upwards [hu,(ae_restrict_iff' hm).mp (d.point_follows e hi hr ho)] with z hz hf
  obtain ⟨hU₀,hj⟩ := hz
  refine ⟨mul_nonneg ht' (add_nonneg hH hU₀),?_⟩
  intro hz j hj'
  obtain ⟨hl,hu'⟩ := Finset.mem_Ico.mp hj'
  have hw (l) (hl : l ≤ s.grid.firstFace y) : z ∈ d.room.self_of_nhds.safe l := by
    intro hh
    rcases hh with hh | hh
    · exact hz (Or.inl hh)
    obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp hh
    exact hz (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hl),hv⟩))
  have hs₀ (l) (hl : l ≤ s.grid.firstFace y) :=
    (hj l (hl.trans e.bound) (hw l hl)).trans (le_add_of_nonneg_left hH)
  exact (earlier_focus_prefix_budget (δ:=δ) (ξ:=ξ) (hu'.trans_le e.bound) hl hu'.le
    (hf hz) (hv.trans (le_add_of_nonneg_right hU₀)) hs₀).trans_eq (mul_div_assoc _ _ _).symm

end Board
end Gauge
end Critical.Shield.Method.Vary