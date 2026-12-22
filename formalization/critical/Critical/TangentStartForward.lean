import Critical.TangentStartBlockNorm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchForwardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchForwardTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


open scoped ENNReal
local notation "Bloc" => Velocity MatrixData
variable {X Y' : Bloc}

def PaidBlock (p : s.Shot y) (h : s.Room w) (σ : ℝ) (X : Bloc) (K : ℝ) : Prop :=
  Start.Paired (ν₁) (h.safe (s.grid.firstFace y)) (h.contact p.bound p.arc)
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

theorem PaidBlock.finite (r : p.PaidBlock h σ X K) : p.blockNorm h σ X 0 ≠ ⊤ :=
  ((p.initial_paid h r).trans_lt ENNReal.ofReal_lt_top).ne

theorem PaidBlock.price (r : p.PaidBlock h σ X K) : p.firstNorm h σ X ≤ K :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (p.initial_paid h r)).trans_eq
    (ENNReal.toReal_ofReal ((show Start.Paired _ _ _ _ _ from r) 0 0).1)

def bill (R : ℝ) := 4*(pairPrice R R+1)
def lump (R : ℝ) := 4*(R*R+1)
def principalBill (R : ℝ) := 4*(graphPrice R+1)

theorem bill_pos (hr : 0 ≤ R) : 0 < bill R := by
  have := shiftPrice_nn hr
  unfold bill pairPrice
  positivity

theorem lump_pos (R : ℝ) : 0 < lump R := by unfold lump;nlinarith [sq_nonneg R]

theorem principalBill_pos (hr : 0 ≤ R) : 0 < principalBill R := by
  have := responsePrice_nn hr
  unfold principalBill graphPrice
  positivity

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

theorem Flight.finite (X : Bloc) : p.blockNorm h σ X 0 ≠ ⊤ := by
  have hg := h.data.g_positive
  let Y := (X.1 • ((1,0,0,0) : Bloc) + X.2.1 • ((0,1,0,0) : Bloc) +
    (X.2.2.1/h.data.g) • ((0,0,h.data.g,0) : Bloc) + ((0,0,0,X.2.2.2) : Bloc))
  have he : Y = X := by
    ext <;> simp [Y,Prod.smul_mk,div_mul_cancel₀ _ hg.ne']
  rw [← he]
  exact ((((r.clock hw).scale _).add ((r.mass hw).scale _)).add
    ((r.variance hw).scale _ ) |>.add (r.tensor hw _)).finite
end Shot
end Gauge
end Critical.Shield.Method.Vary
