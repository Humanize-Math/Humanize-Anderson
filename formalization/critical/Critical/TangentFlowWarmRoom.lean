import Critical.TangentFlowWarmShot
import Critical.TangentFlowWarmPlanes
import Critical.TangentFlowHermitian
import Critical.TangentFlowWarmLift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalWarmRoomInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalWarmRoomTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Cubic (Channels readings commonGap)
open Cubic.Warm Tangent.Even
variable (h : s.Room w)

def responseSize (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (v : Input) (C : ℝ) : Prop :=
  let c := h.contact hj hy
  let R := fun z => h.tangentJet j z v
  ∀ k : I, ∃ d r : ℝ,
    Bound (ν₀) 2 (fun z => Shot.ordinaryColumn c z k) d ∧
    Bound (ν₀) 2 (fun z => Shot.movingColumn c z (h.safe j) v.2.1 R k) r ∧
    radiusTime y^2*(d*r) ≤ C

theorem response_cross {X Y : (ℕ → Ω) → H} {d r : ℝ}
    (hx : Bound (ν₀) 2 X d) (hy : Bound (ν₀) 2 Y r) :
    Integrable (fun z => ‖X z‖*‖Y z‖) (ν₀) ∧
      (∫ z, ‖X z‖*‖Y z‖ ∂ν₀) ≤ d*r := by
  have ha : MemLp (fun z => ‖X z‖) 2 (ν₀) := by simpa using hx.norm.mem
  have hb : MemLp (fun z => ‖Y z‖) 2 (ν₀) := by simpa using hy.norm.mem
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun z => ‖X z‖) (g:=fun z => ‖Y z‖)
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
      (by simpa using ha) (by simpa using hb)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at ht
  exact ⟨ha.integrable_mul hb,ht.trans (mul_le_mul
    (Real.sqrt_le_iff.mpr ⟨hx.pos,hx.moment (by decide)⟩)
    (Real.sqrt_le_iff.mpr ⟨hy.pos,hy.moment (by decide)⟩) (Real.sqrt_nonneg _) hx.pos)⟩

theorem response_columns (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc)
    (hc : h.responseSize hj hy (forward σ w.2.1.2.1 X) C) :
    ColumnPrice (ν₀) (h.records σ X j y) (radiusTime y) C := by
  let c := h.contact hj hy
  let v := forward σ w.2.1.2.1 X
  intro k
  obtain ⟨d,r,h₀,h₁,hb⟩ := hc k
  have hh := response_cross h₀ h₁
  refine ⟨_,_,?_,hh.1,(mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)).trans hb⟩
  filter_upwards [(ae_restrict_iff' (h.safe_meas hj)).mp (h.tangent_symm hw hj v)] with z hz
  have he := Shot.columns c z (h.safe j) v.2.1 (fun z => h.tangentJet j z v)
    (h.observation_time hj hy) hz k
  rw [show -c.s = y from neg_neg _,show c.S = radiusTime y by
    change Real.exp (- -y)^2 = Real.exp y^2
    rw [neg_neg]] at he
  exact he

end Room
end Gauge
end Critical.Shield.Method.Vary
