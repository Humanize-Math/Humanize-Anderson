import Critical.TangentStartMatterColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchBlockNormInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchBlockNormTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open scoped ENNReal
local notation "Bloc" => Velocity MatrixData
local notation "κ₀" => Measure.restrict (ν₀) (E₀)

theorem initial_entry (X : Bloc) (u : UnitTorus × UnitTorus) (z : ℕ → Ω) :
    p.blockEntry h σ X 0 u z =
      Start.entry (c₀) (fun z => p.forwardMap h σ z X) u.1 u.2 z := by
  rw [blockEntry,blockRow,noiseRow,Pi.zero_apply,zero_mul,mul_zero,smul_zero,add_zero]
  rfl

theorem initial_add (X Y : Bloc) (u : UnitTorus × UnitTorus) :
    p.blockEntry h σ (X+Y) 0 u =
      p.blockEntry h σ X 0 u + p.blockEntry h σ Y 0 u := by
  funext z
  simp only [Pi.add_apply,initial_entry,Start.entry,map_add,ContinuousLinearMap.add_apply,
    inner_add_right,mul_add]

theorem initial_scale (X : Bloc) (u : UnitTorus × UnitTorus) (a : ℝ) :
    p.blockEntry h σ (a • X) 0 u = (a:ℂ) • p.blockEntry h σ X 0 u := by
  funext z
  simp only [Pi.smul_apply,initial_entry,Start.entry,map_smul,ContinuousLinearMap.smul_apply,
    ← Complex.coe_smul,inner_smul_right,smul_eq_mul]
  ring

theorem initial_meas (hw : ∀ᶠ u in 𝓝 w, s.Room u) (X : Bloc) (u : UnitTorus × UnitTorus) :
    AEStronglyMeasurable (p.blockEntry h σ X 0 u) (κ₀) := by
  let e : Bloc := (1,0,0,0)
  let y := X + (1-X.1) • e
  have he : X = y + (X.1-1) • e := by
    unfold y
    rw [add_assoc,← add_smul,show (1-X.1)+(X.1-1)=0 by ring,zero_smul,add_zero]
  have hz : y.1 = 1 := by simp [y,e]
  have hm : AEStronglyMeasurable (0 : (ℕ → Ω) → Op) (κ₀) := aestronglyMeasurable_const
  rw [he,p.initial_add,p.initial_scale]
  exact (p.blockEntry_meas h hw hz hm u).add
    ((p.blockEntry_meas h hw (show e.1 = 1 from rfl) hm u).const_smul _)

theorem block_add (hw : ∀ᶠ u in 𝓝 w, s.Room u) (X Y : Bloc) :
    p.blockNorm h σ (X+Y) 0 ≤ p.blockNorm h σ X 0 + p.blockNorm h σ Y 0 := by
  unfold blockNorm
  refine iSup_le fun u => ?_
  rw [p.initial_add]
  exact (eLpNorm_add_le (p.initial_meas h hw X u) (p.initial_meas h hw Y u)
    (by norm_num)).trans (add_le_add (le_iSup (fun t => eLpNorm (p.blockEntry h σ X 0 t) 128 (κ₀)) u)
      (le_iSup (fun t => eLpNorm (p.blockEntry h σ Y 0 t) 128 (κ₀)) u))

theorem block_scale (X : Bloc) (a : ℝ) :
    p.blockNorm h σ (a • X) 0 ≤ ENNReal.ofReal |a| * p.blockNorm h σ X 0 := by
  unfold blockNorm
  refine iSup_le fun u => ?_
  rw [p.initial_scale,eLpNorm_const_smul,← ofReal_norm_eq_enorm,Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (le_iSup (fun t => eLpNorm (p.blockEntry h σ X 0 t) 128 (κ₀)) u) bot_le

def firstNorm (σ : ℝ) (X : Bloc) := (p.blockNorm h σ X 0).toReal

theorem initial_cost (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hf : ∀ X, p.blockNorm h σ X 0 ≠ ⊤) :
    InitialCost (p.firstNorm h σ) := by
  constructor
  · intro X Y
    unfold firstNorm
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf X,hf Y⟩)
      (p.block_add h hw X Y)).trans_eq (ENNReal.toReal_add (hf _) (hf _))
  · intro a X
    unfold firstNorm
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf X))
      (p.block_scale h X a)).trans_eq ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]

theorem initial_paid {X : Bloc}
    (hr : Start.Paired (ν₁) (E₀) (c₀) (fun z => p.forwardMap h σ z X) K) :
    p.blockNorm h σ X 0 ≤ ENNReal.ofReal K := by
  unfold blockNorm
  refine iSup_le fun u => ?_
  have hh := (hr u.1 u.2).close
  rw [funext (p.initial_entry h X u)]
  simpa only [Nat.cast_ofNat] using hh
end Shot
end Gauge
end Critical.Shield.Method.Vary
