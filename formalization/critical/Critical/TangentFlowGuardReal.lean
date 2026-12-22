import Critical.TangentFlowGuardTerms
import Critical.TangentFlowGuardPhysical
import Critical.TangentFlowGuardJet
import Critical.MeterExponent
import Critical.TangentFlowJumpMask

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalGuardRealInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalGuardRealTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
variable (h : s.Room w)
local notation "a₀" => Readout.reference h.data
local notation "τ₀" => s.grid.logPoint (j+1)

def commonInsertion (j : ℕ) (v : Input) (i k : I) : Cubic.Slot (ℕ → Ω) :=
  ⟨(h.jumpInsertion j v i k).value,
    (h.safe (j+1)).indicator (fun z => Cubic.markChange (a₀)
      (s.grid.logPoint (j+1)) v.2.1 (h.fixedField j) (h.fixedField (j+1)) (h.jetAt v j)
        (h.jetAt v (j+1)) z i k)⟩

theorem common_eq (hj : j < s.grid.k) (σ : ℝ) (X : Bloc) (i k : I) :
    h.commonInsertion j (forward σ w.2.1.2.1 X) i k =
      Cubic.commonGap (h.safe (j+1)) (h.records σ X (j+1) (τ₀) i k)
        (h.records σ X j (τ₀) i k) := by
  let L : Cubic.Slot (ℕ → Ω) → Cubic.Slot (ℕ → Ω) :=
    fun p => ⟨p.value,(h.safe (j+1)).indicator p.tangent⟩
  refine Eq.trans ?_ (congrArg L (h.records_gap hj σ X i k).symm)
  simp only [L,commonInsertion,Cubic.jumpSlot,jumpInsertion]
  congr 1
  funext z
  by_cases hz : z ∈ h.safe (j+1)
  · simp [Set.indicator,hz]
  simp [Set.indicator,hz]

theorem guarded (ha : s.Account (Real.exp (2*A)))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k)
    (hQ : 40 ≤ Real.exp A)
    (hU : Cubic.ColumnBounds (a₀) (τ₀) (h.fixedField j) (Real.exp A))
    (hV : Cubic.ColumnBounds (a₀) (τ₀) (h.fixedField (j+1)) (Real.exp A))
    (he : (ν₀).real (h.safe (j+1))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    {X : Bloc} (hL : 0 ≤ L) (hv : ‖forward σ w.2.1.2.1 X‖ ≤ Real.exp (13*A)*L) :
    Cubic.Guard ν₀ (h.safe (j+1)) (h.records σ X j (τ₀))
      (h.records σ X (j+1) (τ₀)) (h.commonInsertion j (forward σ w.2.1.2.1 X)) (τ₀) A L := by
  let v := forward σ w.2.1.2.1 X
  have h₀ := h.active hj.le (show τ₀ ∈ s.grid.arc j from
    ⟨s.grid.logPoint_mono (Nat.le_succ _),le_rfl⟩)
  have h₁ := h.active hj (show τ₀ ∈ s.grid.arc (j+1) from
    ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩)
  refine ⟨hQ,hU.start,h.common_eq hj σ X,h.safe_meas hj,
    h₀.admissible (v:=v.2.1) (h.safe_meas hj.le) (h.finite_jet hw hj.le v),
    h₁.admissible (v:=v.2.1) (h.safe_meas hj) (h.finite_jet hw hj v),
    fun _ _ hk z => hU.ordinary h₀ z hk,fun _ _ hk z => hV.ordinary h₁ z hk,?_,?_⟩
  · intro i k z hz
    change ⟪Cubic.wave (a₀) (h.fixedField (j+1)) (τ₀) z (e i),
      (h.safe (j+1)).indicator (fun x => Cubic.drive (a₀) v.2.1 (h.jetAt v (j+1) x)
        (τ₀) (Cubic.analytic (a₀) (h.fixedField (j+1)) (τ₀) x) k) z⟫_ℂ = 0
    rw [Set.indicator_of_not_mem hz,inner_zero_right]
  have hc : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  have hb : (ν₀).real (h.safe (j+1))ᶜ ≤ Real.exp (-(110+2*historyExponent m)*A) :=
    he.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hc]) s.pos.le))
  have hk : ‖kinetic v.2.1‖ ≤ Real.exp (13*A)*L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv)))
  exact hU.exception h₀ s.pos (historyExponent_nonneg m) (h.safe_meas hj) hb hL hk
    (h.velocity_trial ha hw hj.le hv)

end Room
end Gauge
end Critical.Shield.Method.Vary
