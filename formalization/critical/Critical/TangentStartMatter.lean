import Critical.TangentStartBatch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchMatterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchMatterTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {t : ℝ}

theorem initial_bound (hd : (c₀).S*|w.2.1.1 - 1| ≤ t*(h.data.g*R)) :
    ∀ᵐ z ∂(ν₀).restrict (E₀), ∀ f : H,
     (c₀).S*‖(c₀).b.V z f‖ ≤ t*(h.data.g*R)*‖f‖ +
      (c₀).S*‖h.earlier (k₀) z f‖ + (c₀).S*‖h.fresh φ z f‖ := by
  filter_upwards [ae_restrict_mem (h.safe_meas p.bound)] with z hz
  intro f
  have he : (c₀).b.V z = s.potentialAt (k₀) w z := (h.potential (k₀) z).symm
  have hs := (c₀).positive
  rw [he,h.split_potential (k₀) z (h.safe_good hz).1,h.rough_eq,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.neg_apply]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) hs.le).trans ?_
  rw [mul_add,mul_add,norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_neg,
    ← mul_assoc (c₀).S]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) le_rfl) le_rfl

def slopeSource (h : s.Room w) (d : JetSplit φ) :=
  logSource (Seed.copy W 0) h.data.i d h.data.g

/-- All three Gaussian fields live on a common probability space. -/
structure Flight (p : s.Shot y) (h : s.Room w) (d : JetSplit φ) (C R σ t : ℝ) : Prop where
  zones : p.Zones h C σ
  trial : Start.Trial (ν₁) (h.safe (s.grid.firstFace y)) (h.contact p.bound p.arc)
    (h.fresh φ) (h.earlier (s.grid.firstFace y)) R h.data.g (t^4)
  slope : Start.Source (ν₁) (h.safe (s.grid.firstFace y)) (h.contact p.bound p.arc)
    (slopeSource h d) R h.data.g (t^4) (h.data.g/t^2)
  time : (h.contact p.bound p.arc).S = σ^2
  cutoff : Real.exp (-(A+2)) < h.data.i.ε
  payment : R*t^4 ≤ X₀
  cost : h.data.g^2*(t^4)^3 ≤ h.data.g/t^2
  unit : 1 ≤ t
  rate : 1/A ≤ h.data.g/t^2
  length : 1 ≤ A

variable {p h}

theorem Flight.comparison (r : p.Flight h d₀ C R σ t) :
    h.data.g/t^2 ≤ h.data.g :=
  div_le_self h.data.g_positive.le (one_le_pow₀ r.unit)

theorem Flight.combined (r : p.Flight h d₀ C R σ t) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hy : 0 ≤ Y) (hv : ‖v.2.1.2.2‖ ≤ Y)
    (hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.initialJet v s.surface z‖) (X₀*Y))
    (hl : Start.Test (ν₁) (E₀) (c₀) (h.initialJet v s.surface) K) :
    Start.Paired (ν₁) (E₀) (c₀) (fun z => p.tangentMap h z v)
      (4*(graphPrice R*‖kinetic v.2.1‖ + (K + 1/A*Y))) := by
  refine (r.trial.paired v.2.1 (hl.add (r.zones.dynamic_test hw hy hv hk))).congr ?_
  filter_upwards [p.tangentMap_eq h hw v] with z hz
  rw [hz,terminal,initial_split]
  rfl
end Shot
end Gauge
end Critical.Shield.Method.Vary
