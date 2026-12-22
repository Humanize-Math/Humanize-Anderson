import Critical.TangentStartZones

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchZonesJetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchZonesJetTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ} {r : Rules}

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h}

theorem Zones.dynamic_weight (hw : ∀ᶠ u in 𝓝 w, s.Room u) (r : p.Zones h C σ)
    (hy : 0 ≤ Y) (hv : ‖v.2.1.2.2‖ ≤ Y)
    (hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.initialJet v s.surface z‖) (X₀*Y)) :
    Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.earlierJet (k₀) v z‖) (4*X₀^2*Y) := by
  have hx := zero_le_one.trans r.big
  have hs := (c₀).positive
  have hk' : Major (ν₁) (E₀) 256 (fun z => (c₀).S*h.weightAt v z) (X₀*Y+X₀*Y) := by
    refine ((Major.fixed (by decide : 0 < 256) (mul_nonneg hx hy)).add hk).mono le_rfl
      (.of_forall fun z => ?_)
    rw [weightAt,mul_max_of_nonneg _ _ hs.le]
    refine max_le ?_ (le_add_of_nonneg_left (mul_nonneg hx hy))
    rw [mul_left_comm,mul_comm ‖_‖]
    exact (mul_le_mul (r.reserve.trans r.budget) hv (norm_nonneg _) hx).trans
      (le_add_of_nonneg_right (by positivity))
  refine (hk'.scale (by positivity : 0 ≤ 2*X₀)).mono (le_of_eq (by ring)) ?_
  filter_upwards [ae_restrict_of_ae (h.speed_bound hw v p.bound),
    ae_restrict_mem (h.safe_meas p.bound)] with z hz he
  refine (mul_le_mul_of_nonneg_left (hz (h.safe_good he)) hs.le).trans ?_
  have hd : 0 ≤ h.weightAt v z := (norm_nonneg _).trans (le_max_right _ _)
  rw [mul_left_comm (c₀).S]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r.speed (by norm_num))
    (mul_nonneg hs.le hd)

theorem Zones.dynamic_test (hw : ∀ᶠ u in 𝓝 w, s.Room u) (r : p.Zones h C σ)
    (hy : 0 ≤ Y) (hv : ‖v.2.1.2.2‖ ≤ Y)
    (hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.initialJet v s.surface z‖) (X₀*Y)) :
    Start.Test (ν₁) (E₀) (c₀) (h.earlierJet (k₀) v) (1/A*Y) := by
  have hc := zero_le_one.trans r.regular.big
  have hx := zero_le_one.trans r.big
  have hu := pow_nonneg (inv_nonneg.mpr hx) 3
  intro x x'
  refine ((r.dynamic v).paid hu hc hu (r.dynamic_weight hw hy hv hk) r.actual
    r.regular x x').less ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right r.derivative hy)
end Shot
end Gauge
end Critical.Shield.Method.Vary
