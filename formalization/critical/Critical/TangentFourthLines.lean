import Critical.TangentFourthLeadingNoise
import Critical.TangentFourthObserve

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthLinesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthLinesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


local notation "Bloc" => Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open TwoLoop.Return.Difference
open TwoLoop.Return.Difference.Fourth (even Estimate)

def pairedSymbol (p : s.Shot y) (h : s.Room w)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) :
    Bloc →ₗ[ℝ] (I → ℝ) := even.comp (p.spectrum h hw σ)

theorem pairedSymbol_apply (p : s.Shot y) (h : s.Room w)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) (X : Bloc) :
    p.pairedSymbol h hw σ X = even (p.spectrum h hw σ X) := rfl

theorem symbol_project (p : s.Shot y) (h : s.Room w)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) (X : Bloc) :
    Match.project (p.pairedSymbol h hw σ X) = Match.project (p.spectrum h hw σ X) :=
  Fourth.even_project _

theorem symbol_zero (p : s.Shot y) (h : s.Room w)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) (X : Bloc) :
    p.pairedSymbol h hw σ X 0 = p.spectrum h hw σ X 0 :=
  Fourth.even_zero _

theorem noise_integral (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hi : Real.exp (-(A+2)) < h.data.i.ε)
    (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0) (hg : 0 < w.2.1.2.1)
    (σ : ℝ) (k : I) :
    Integrable (p.noiseResidual h k) ν₀ ∧
    (∫ z, p.noiseResidual h k z ∂ν₀) =
      p.spectrum h hw σ (0,0,2*(w.2.1.2.1)^2,0) k -
      (2*(w.2.1.2.1)^2) * shifted φ h.data.i.ε (c₀).S h.data.G k := by
  obtain ⟨hl,hu⟩ := p.quadratic_mean h hi hm (noiseMove w) k
  have hr := (integrable_indicator_iff (h.safe_meas p.bound)).mpr
    (p.response_int h hw (noiseMove w) k)
  refine ⟨hr.sub hl,?_⟩
  unfold noiseResidual
  rw [integral_sub hr hl,integral_indicator (h.safe_meas p.bound),
    p.spectrum_expansion,noise_forward _ hg,hu]
  simp only [noiseMove,neg_zero,zero_mul,add_zero]
  ring

theorem Flight.noise_symbol (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t) (hf : p.Signal h σ t φ)
    (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0) (hg : 0 < w.2.1.2.1)
    (hs : Estimate (shifted φ h.data.i.ε (c₀).S h.data.G) (b*σ^2)) :
    Estimate (p.pairedSymbol h hw σ (0,0,w.2.1.2.1,0))
      (σ^2*((2*(w.2.1.2.1))⁻¹*(40960*t^(-127:ℤ)+2*(w.2.1.2.1)^2*b))) := by
  have hx := r.noise_fourth hw f hf
  let v : Bloc := (0,0,2*(w.2.1.2.1)^2,0)
  let F := shifted φ h.data.i.ε (c₀).S h.data.G
  have hj (k) := noise_integral (p := p) (h := h) hw r.cutoff hm hg σ k
  have he := Fourth.lifted (f := p.spectrum h hw σ v - (2*(w.2.1.2.1)^2) • F)
    hx (fun k => (hj k).1) (fun k => (hj k).2)
  rw [map_sub,map_smul,show even F = F from Fourth.even_shifted _ _ _ _] at he
  have hh := he.add (hs.scale (2*(w.2.1.2.1)^2))
  have hl : (2*(w.2.1.2.1)) • ((0,0,w.2.1.2.1,0) : Bloc) = v := by
    simp [v,Prod.smul_mk]
    ring
  change Estimate (p.pairedSymbol h hw σ v - (2*(w.2.1.2.1)^2) • F + (2*(w.2.1.2.1)^2) • F) _ at hh
  rw [sub_add_cancel,← hl,map_smul] at hh
  have hd := hh.scale (2*(w.2.1.2.1))⁻¹
  rw [inv_smul_smul₀ (by positivity : 2*(w.2.1.2.1) ≠ 0),
    abs_of_pos (by positivity : 0 < (2*(w.2.1.2.1))⁻¹),
    abs_of_pos (by positivity : 0 < 2*(w.2.1.2.1)^2)] at hd
  refine hd.weaken (le_of_eq ?_)
  have hp := f.room
  generalize t^(-127:ℤ)=l
  ring_nf
  field_simp
  ring

theorem Flight.time_symbol (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t)
    (hu : p.Signal h σ t d₀.up) (hd : p.Signal h σ t d₀.down)
    (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0) :
    Estimate (p.pairedSymbol h hw σ (1,0,0,0) - mode φ h.data.i.ε (c₀).S h.data.G (w.2.1.2.1) 0)
      (σ^2*(20480*(|d₀.a|+|d₀.b|+1)*t^(-127:ℤ))) := by
  have hx := r.time_fourth hw f hu hd
  have hj (k) := p.length_integral h hw r.cutoff hm σ k
  have he := Fourth.lifted (f := p.spectrum h hw σ (1,0,0,0) -
    (w.2.1.2.1)^2 • mode φ h.data.i.ε (c₀).S h.data.G 1 0)
    hx (fun k => (hj k).1) (fun k => (hj k).2)
  rw [map_sub,map_smul,Fourth.even_mode] at he
  rw [pairedSymbol_apply,Fourth.mode_formula hm]
  refine he.weaken (le_of_eq ?_)
  have hp := f.room
  generalize t^(-127:ℤ)=l
  ring_nf
  field_simp
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
