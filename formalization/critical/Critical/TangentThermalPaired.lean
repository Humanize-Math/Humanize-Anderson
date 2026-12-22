import Critical.TangentThermalAperture

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovThermalPairedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovThermalPairedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Room

open Shot Outer
namespace Optic
variable (p : s.Optic y j) (h : s.Room w)
local notation "c₀" => p.contact h
local notation "k₀" => j

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe (k₀)
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}


variable {p h} {t : ℝ}
local notation "Bloc" => Tangent.Match.Velocity MatrixData
variable {X Y' : Bloc}

def PaidBlock (p : s.Optic y j) (h : s.Room w) (σ : ℝ) (X : Bloc) (K : ℝ) : Prop :=
  Start.Paired (ν₁) (h.safe (j)) (p.contact h)
    (fun z => p.forwardMap h σ z X) K

theorem PaidBlock.add (r : p.PaidBlock h σ X K) (l : p.PaidBlock h σ Y' J) :
    p.PaidBlock h σ (X+Y') (K+J) := by
  refine (Start.Paired.add r l).congr (.of_forall fun z => ?_)
  rw [map_add,Pi.add_apply]

theorem PaidBlock.scale (r : p.PaidBlock h σ X K) (a : ℝ) :
    p.PaidBlock h σ (a • X) (|a| * K) := by
  refine (Start.Paired.scale r a).congr (.of_forall fun z => ?_)
  rw [map_smul,Pi.smul_apply]

theorem PaidBlock.less (r : p.PaidBlock h σ X K) (ha : K ≤ J) :
    p.PaidBlock h σ X J := Start.Paired.less r ha

variable (r : p.Flight h d₀ C R σ t) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
include r hw

theorem Flight.clock : p.PaidBlock h σ (1,0,0,0) (bill R*(h.data.g/t^2)) := by
  refine (r.time_column hw).congr (.of_forall fun z => ?_)
  rw [forwardMap,LinearMap.comp_apply,length_forward]

theorem Flight.mass : p.PaidBlock h σ (0,1,0,0) (lump R) := by
  refine (r.mass_column hw).congr (.of_forall fun z => ?_)
  rw [forwardMap,LinearMap.comp_apply,scalar_forward]

theorem Flight.tensor (u : MatrixData) :
    p.PaidBlock h σ (0,0,0,u) (principalBill R*‖u‖) := by
  refine (r.matrix_column hw u).congr (.of_forall fun z => ?_)
  rw [forwardMap,LinearMap.comp_apply,matrix_forward]

theorem Flight.variance :
    p.PaidBlock h σ (0,0,h.data.g,0) (bill R) := by
  have hg := h.data.g_positive
  have hc : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have hb : p.PaidBlock h σ (0,0,2*h.data.g^2,0) (bill R*h.data.g) := by
    refine (r.noise_column hw).congr (.of_forall fun z => ?_)
    rw [forwardMap,LinearMap.comp_apply,hc,noise_forward _ (hc ▸ hg)]
  have he : ((2*h.data.g)⁻¹:ℝ) • ((0,0,2*h.data.g^2,0) : Bloc) =
      (0,0,h.data.g,0) := by
    ext <;> simp [Prod.smul_mk]
    field_simp
    ring
  rw [← he]
  refine (hb.scale _).less ?_
  rw [abs_of_pos (by positivity)]
  have hh := bill_pos (zero_le_one.trans r.trial.regular.big)
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [mul_pos hh hg]


omit r hw in
theorem Flight.move (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (ha : |a| ≤ h.data.g/t^2) (hb : |b/h.data.g| ≤ h.data.g/t^2) :
    p.PaidBlock h σ (1,a,b,0) (blockPrice R*(h.data.g/t^2)) := by
  have he : ((1,a,b,0):Tangent.Match.Velocity MatrixData) = (1,0,0,0)+
      a • ((0,1,0,0):Tangent.Match.Velocity MatrixData)+(b/h.data.g) • ((0,0,h.data.g,0):Tangent.Match.Velocity MatrixData) := by
    ext <;> simp [Prod.smul_mk,div_mul_cancel₀ _ h.data.g_positive.ne']
  rw [he]
  refine (((r.clock hw).add ((r.mass hw).scale a)).add ((r.variance hw).scale _)).less ?_
  have hr := zero_le_one.trans r.trial.regular.big
  have h₁ := mul_le_mul_of_nonneg_right ha (lump_pos R).le
  have h₂ := mul_le_mul_of_nonneg_right hb (bill_pos hr).le
  have h₃ := mul_le_mul_of_nonneg_right (block_price hr).2.1 ((abs_nonneg _).trans ha)
  linarith only [h₁,h₂,h₃]
end Optic
end Gauge
end Critical.Shield.Method.Vary


