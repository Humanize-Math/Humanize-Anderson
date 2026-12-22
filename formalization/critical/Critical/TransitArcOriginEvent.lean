import Critical.TransitArcOriginRare
import Critical.TransitHeatQuietPrice
import Critical.TransitArcOriginAtBase

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginEventInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcOriginEventTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable {x : State} (h : s.Room (-A,x,0)) (hw : ∀ᶠ u in 𝓝 (-A,x,(0:State)), s.Room u)
local notation "τ₀" => s.grid.logPoint (j+1)


def QuietSwitch (h : s.Room (-A,x,0)) (j : ℕ) (b : ℝ) :=
  ∀ p : Ends, ∃ E : Set (ℕ → Ω), MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(8*b)*A) ∧
    ∀ z ∉ E, z ∈ h.safe (j+1) ∧ h.Quiet (j+1) 0 p.1 z ∧ h.Quiet (j+1) 0 p.2 z

theorem quiet_switches (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hu : β ≤ 1) (hb : 8*b < 3*β/4) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} {R u J y : ℝ},
    MeanPath.Interior (s.sample x) P R u → Trajectory.Body.Safe β J A x →
    s.FreeLevel x → s.Shot y → y ≤ -β*A →
    ∀ (h : s.Room (-A,x,0)) {j : ℕ}, j < s.grid.firstFace y → h.QuietSwitch j b := by
  filter_upwards [rare_window q 0 q.beta,alarm_windows q.beta B,
      eventually_ge_atTop (1/(3*β/4-8*b))]
    with A hr hw ha s x R u J y hi hx fr p hy h j hj z
  have hc : j+1 ≤ s.grid.k := (show j+1 ≤ s.grid.firstFace y from hj).trans p.bound
  have ht := active_at_base hi hx h hw.1 hw.2 hc
  obtain ⟨S,hm,hs,hh⟩ := h.few hc ht (Real.exp_pos _).le 0
    (hr ((Nat.cast_le.mpr hc).trans s.grid.count)) z
  have he := (measureReal_mono (μ:=(ν₀)) (compl_subset_compl.mpr
    (Shot.later_safe h (show j+1 ≤ s.grid.firstFace y from hj)))).trans (fr.rare p hy h)
  have he' : (ν₀).real (h.safe (j+1))ᶜ ≤ Real.exp (-(3*β/4)*A) := by
    refine he.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ s.pos.le))
    linarith only [hu,crudePrice_ge m,abs_nonneg m.badRate]
  refine ⟨S ∪ (h.safe (j+1))ᶜ,hm.union (h.safe_meas hc).compl,?_,?_⟩
  · have hb' := (div_le_iff₀ (sub_pos.mpr hb)).mp ha
    refine (measureReal_union_le _ _).trans ((add_le_add hs he').trans ?_)
    rw [←two_mul]
    have h₀ : 2 ≤ Real.exp ((3*β/4-8*b)*A) := by
      linarith only [Real.add_one_le_exp ((3*β/4-8*b)*A),hb']
    refine (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    congr 1
    ring
  intro t ht
  have ht' := hh t (fun h₀ => ht (Or.inl h₀))
  exact ⟨not_not.mp (fun h₀ => ht (Or.inr h₀)),ht' _ (.inl rfl),ht' _ (.inr rfl)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
