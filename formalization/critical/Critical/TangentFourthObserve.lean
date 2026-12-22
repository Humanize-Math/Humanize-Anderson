import Critical.TangentFourthEven
import Critical.TangentFourthInsertions

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthObserveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthObserveTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def signalAt (p : s.Shot y) (h : s.Room w) (ψ : UnitTorusMollifier) :=
  Outer.Block.short (h.safe (s.grid.firstFace y)) (h.fresh ψ)
    (liftOp (h.contact p.bound p.arc))
    (Outer.Block.direct φ (Seed.copy W 0) h.data.i (h.contact p.bound p.arc) h.data.g)

def Signal (p : s.Shot y) (h : s.Room w) (σ t : ℝ) (ψ : UnitTorusMollifier) :=
  Outer.Block.Fourth (Seed.product P) Set.univ σ (t^(-127:ℤ)/σ^2) (p.signalAt h ψ)

def noiseResidual (p : s.Shot y) (h : s.Room w) (k : I) (z : ℕ → Ω) :=
  (h.safe (s.grid.firstFace y)).indicator (p.responseAt h (noiseMove w) k) z -
    p.quadraticAt h (noiseMove w) k z

theorem signal_apply (p : s.Shot y) (h : s.Room w) (ψ : UnitTorusMollifier)
    (z : ℕ → Ω) (k : I) :
    p.signalAt h ψ z k = (h.safe (s.grid.firstFace y)).indicator (p.freshQuad h ψ k) z - 2*p.bornQuad h ψ k z := by
  by_cases hz : z ∈ h.safe (s.grid.firstFace y) <;>
    simp [signalAt,Outer.Block.short,Outer.Block.direct,Outer.Block.entry,
      hz,freshQuad,bornQuad,wave_formula,Room.fresh]

theorem inserted_apply (p : s.Shot y) (h : s.Room w) (v : Input) (z : ℕ → Ω) (k : I) :
    p.inserted h v z k = (h.safe (s.grid.firstFace y)).indicator (fun z => (p.insertionAt h v k z).re) z := by
  by_cases hz : z ∈ h.safe (s.grid.firstFace y) <;> simp [inserted,hz]

theorem noise_born (p : s.Shot y) (h : s.Room w) (z : ℕ → Ω) (k : I) :
    p.quadraticAt h (noiseMove w) k z = 2*p.bornQuad h φ k z := by
  have he (x : H) :
      (⟪h.fresh φ z (e k),x⟫_ℂ).re = (⟪h.fresh φ z x,e k⟫_ℂ).re := by
    rw [h.fresh_symm,← inner_conj_symm,Complex.conj_re]
  have hz : h.roughJet (noiseMove w) z = h.roughAt z := by
    simp [Room.roughJet,Room.rawJet,noiseMove,Room.roughAt,Room.raw]
  rw [quadraticAt,hz,h.rough_eq]
  simp only [bornQuad,mixedAt,potentialCross,ContinuousLinearMap.neg_apply,map_neg,
    inner_neg_left,inner_neg_right,Complex.neg_re,Complex.add_re,he]
  ring

theorem noise_difference (p : s.Shot y) (h : s.Room w) (z : ℕ → Ω) :
    p.signalAt h φ z - p.inserted h (noiseMove w) z = fun k => p.noiseResidual h k z := by
  funext k
  rw [Pi.sub_apply,signal_apply,inserted_apply,noiseResidual,noise_born]
  by_cases hz : z ∈ h.safe (s.grid.firstFace y)
  · have hd := (h.safe_good hz).1
    simp only [indicator_of_mem hz,p.noise_response h k z hz,Room.clippedJet,if_pos hd,
      h.rough_eq,sandwiched,quadratic,freshQuad,ContinuousLinearMap.neg_apply,inner_neg_left,
      Complex.neg_re,neg_neg]
    ring
  · simp [hz]

theorem Flight.noise_fourth (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t) (hf : p.Signal h σ t φ) :
    Outer.Block.Fourth (ν₁) Set.univ σ (t^(-127:ℤ)/σ^2+t^(-127:ℤ)/σ^2)
      (fun z k => p.noiseResidual h k z) := by
  unfold Signal at hf
  exact (hf.sub (r.insert_noise hw f)).transfer (.of_forall fun z => p.noise_difference h z)

theorem Flight.time_fourth (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t)
    (hu : p.Signal h σ t d₀.up) (hd : p.Signal h σ t d₀.down) :
    Outer.Block.Fourth (ν₁) Set.univ σ
      (|d₀.a| * (t^(-127:ℤ)/σ^2)+|d₀.b| * (t^(-127:ℤ)/σ^2)+t^(-127:ℤ)/σ^2)
      (fun z k => p.lengthResidual h k z) := by
  unfold Signal at hu hd
  refine (((hu.scale d₀.a).sub (hd.scale d₀.b)).sub (r.insert_time hw f)).transfer ?_
  rw [Measure.restrict_univ]
  filter_upwards [h.derivative_eq d₀ r.cutoff] with z hz
  funext k
  by_cases he : z ∈ h.safe (s.grid.firstFace y) <;>
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,inserted_apply,signal_apply,
      lengthResidual,he,indicator,ite_true,ite_false,not_false_eq_true,
      p.length_response h d₀ z hz,p.length_born h d₀ z hz] <;> ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
