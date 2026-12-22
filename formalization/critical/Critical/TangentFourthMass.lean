import Critical.TangentFourthLines

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthMassInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthMassTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open TwoLoop.Return.Difference
open TwoLoop.Return.Difference.Fourth (even Estimate)

def liftRows (p : s.Shot y) (h : s.Room w) (σ t : ℝ) :=
  Outer.Block.Rows (Seed.product P) Set.univ 2 4 σ (t^(-45:ℤ))
    (liftOp (h.contact p.bound p.arc))

theorem square_fourth (hr : p.liftRows h σ t) (hs : 0 < σ) :
    Outer.Block.Fourth (ν₁) Set.univ σ
      (2*(16*t^(-45:ℤ)*1)+16*t^(-45:ℤ)*t^(-45:ℤ))
      (fun z k => (waveSquare (c₀) k z).re) := by
  unfold liftRows at hr
  have h₀ : Outer.Block.Fourth (ν₁) Set.univ σ 0
      (fun _ => Outer.Block.entry 1 1) :=
    Outer.Block.Fourth.constant (fun _ => Outer.Block.entry_constant 1
      (fun d => bracket_one _))
  have hl := hr.fourth hs.le (Outer.Block.Rows.unit (by decide) hs.le)
  have hh := hr.fourth hs.le hr
  have he := (h₀.add (hl.scale 2)).add hh
  rw [zero_add,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  refine he.transfer (.of_forall fun z => ?_)
  funext k
  have hu : (⟪e k,liftOp (c₀) z (e k)⟫_ℂ).re =
      (⟪liftOp (c₀) z (e k),e k⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Outer.Block.entry,
    ContinuousLinearMap.one_apply,waveSquare,wave_formula,
    inner_add_left,inner_add_right,Complex.add_re,hu]
  ring

theorem Flight.mass_symbol (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t)
    (hr : p.liftRows h σ t) :
    Estimate (p.pairedSymbol h hw σ (0,1,0,0))
      (σ^2*(20480*(2*(16*t^(-45:ℤ))+16*t^(-45:ℤ)*t^(-45:ℤ)+t^(-127:ℤ)))) := by
  let U := fun z k => (h.safe (k₀)).indicator (p.responseAt h (scalarMove σ) k) z
  have hs := f.room
  have he := (((square_fourth hr hs).scale (-(1/σ^2))).shut (E₀)).sub (r.insert_mass hw f)
  have hu := he.transfer (V := U) (by
    refine .of_forall fun z => ?_
    funext k
    by_cases hz : z ∈ E₀ <;>
      simp [inserted_apply,hz,U,p.scalar_response h])
  have hi (k : I) : Integrable (fun z => U z k) ν₀ :=
    (integrable_indicator_iff (h.safe_meas p.bound)).mpr (p.response_int h hw (scalarMove σ) k)
  have hh (k : I) : (∫ z, U z k ∂ν₀) = p.spectrum h hw σ (0,1,0,0) k := by
    unfold U
    rw [integral_indicator (h.safe_meas p.bound),p.spectrum_expansion,scalar_forward]
  refine (Fourth.lifted hu hi hh).weaken (le_of_eq ?_)
  rw [abs_neg,abs_of_pos (by positivity : 0 < 1/σ^2)]
  generalize t^(-127:ℤ)=l
  generalize t^(-45:ℤ)=l'
  ring_nf
  field_simp
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
