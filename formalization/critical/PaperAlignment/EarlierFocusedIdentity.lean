import PaperAlignment.EarlierFocusedFree
import PaperAlignment.EarlierProbePhysical
import Critical.TransitFixedReturn

/-! Exact return of a frozen decision probe to an arbitrary physical boundary. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedIdentityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1450000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol

def earlierFocusedReturn (hj : j < s.grid.k) {i : ℕ} (hi : i ≤ s.grid.k)
    {u : ℝ} (hu : u ∈ s.grid.arc i) (z : ℕ → Ω) (f : H) :=
  returned (h.frozenFace hj) (h.contact hi hu) z
    (Frozen.Reference.adjusted h hj z h.frozen_above f)

theorem earlier_focused_identity (hj : j < s.grid.k) {i : ℕ} (hi : i ≤ s.grid.k)
    {u : ℝ} (hu : u ∈ s.grid.arc i) (z : ℕ → Ω) (f : H) :
    let b := h.contact hi hu
    h.earlierFocusedReturn hj hi hu z f =
      earlierFocusedLeg (Screen.corr (decisionMatrix) (τ)) (Screen.corr h.symbol b.S) f
        (h.selected hj z f) -
      (s.potentialAt j w z-s.potentialAt i w z) (h.selected hj z f) := by
  intro b
  let c := h.frozenFace hj
  have hc : c.a.L c.s = Screen.corr h.symbol (τ) := by
    rw [←c.corr_eq,h.frozen_time hj]; rfl
  have hb : b.a.L b.s = Screen.corr h.symbol b.S := by
    rw [←b.corr_eq];rfl
  have hp : c.b.V z = s.potentialAt j w z := by
    change h.frozenV j z = _
    rw [h.frozenV_eq hj.le]
  have hp' : b.b.V z = s.potentialAt i w z := (h.potential i z).symm
  have he : increment c b z + Frozen.Reference.shift (a:=decisionMatrix) h (j:=j) =
      (s.potentialAt j w z-s.potentialAt i w z) +
      (Screen.corr (decisionMatrix) (τ) - Screen.corr h.symbol b.S) := by
    rw [increment,hc,hb,hp,hp',Frozen.Reference.shift]
    abel
  rw [earlierFocusedReturn,returned,Frozen.Reference.adjusted_green,Frozen.Reference.adjusted]
  let g := h.selected hj z f
  change f - Frozen.Reference.shift (a:=decisionMatrix) h (j:=j) g - increment c b z g =
    f - (Screen.corr (decisionMatrix) (τ) g - Screen.corr h.symbol b.S g) -
    (s.potentialAt j w z-s.potentialAt i w z) g
  rw [←sub_add_eq_sub_sub,add_comm,←ContinuousLinearMap.add_apply,he,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply (Screen.corr _ _)]
  abel

end Room
end Gauge
end Critical.Shield.Method.Vary