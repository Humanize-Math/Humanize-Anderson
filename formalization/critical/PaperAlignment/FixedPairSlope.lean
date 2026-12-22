import PaperAlignment.FixedJet
import Critical.MeterBaseSlope

/-! Exact resolvent difference quotient with two distinct physical
endpoints, both read at one fixed matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

local notation "Pair" => Input × State
local notation "j₀" => g.grid.firstFace y
open Tangent
variable {x₁ : State}

theorem fixed_pair_value (k : Grid 4) (z : ℕ → Ω) {t : ℝ} {v : Input}
    (hu : g.Room (w+t • v)) (hc : Allows β (w+t • v) x₀) (ht : t ≠ 0) :
    let f := p.testVector h hx₀ k z
    let l := p.testVector hu hc k z
    p.testSecant x₀ w v k t z =
      -(refSum t₀ (kinetic x₀) k)^2 *
        (⟪fieldStep (g:=g) j₀ w v t z f,(l:UnitTorusL2)⟫_ℂ).re := by
  intro f l
  let e := torusOperatorMode 1 k
  let a := refSum t₀ (kinetic x₀) k
  let S := reaction (hu.contact p.bound p.arc).b t₀ (kinetic x₀) z
  let X := fieldStep (g:=g) j₀ w v t z f
  have hf : S (e+(t:ℂ) • X) = (f:UnitTorusL2) := p.fixed_screen_step h hx₀ k z hu hc ht
  have hs : Meter.Symmetric S := (p.secure_read hu hc).symmetric z
  have he : (⟪e,S X⟫_ℂ).re = (⟪X,S e⟫_ℂ).re := by
    rw [← hs,← inner_conj_symm,Complex.conj_re]
  rw [testSecant,p.atMatrix_eq hu,p.atMatrix_eq h]
  change ((a^2*(⟪e,S e⟫_ℂ).re-a)-(a^2*(⟪e,(f:UnitTorusL2)⟫_ℂ).re-a))/t =
    -a^2*(⟪X,S e⟫_ℂ).re
  rw [← hf,map_add,map_smul,inner_add_right,inner_smul_right,
    Complex.add_re,Complex.re_ofReal_mul,he]
  field_simp
  ring

open Classical in
def pairSlope (v : Input) (k : Grid 4) (a : Pair × ℝ) :=
  if g.Room a.1.1 ∧ Allows β a.1.1 a.1.2 ∧
     g.Room (a.1.1+a.2 • v) ∧ Allows β (a.1.1+a.2 • v) a.1.2
  then p.testSecant a.1.2 a.1.1 v k a.2 else fun _ => (0:ℝ)

theorem pairSlope_meas (v : Input) (k : Grid 4) (a : Pair × ℝ) :
    Measurable (p.pairSlope v k a) := by
  rw [pairSlope]
  split
  · next ha =>
      exact ((p.atMatrix_meas ha.2.2.1 ha.2.2.2 k).sub (p.atMatrix_meas ha.1 ha.2.1 k)).div_const _
  exact measurable_const


end Shot
end Gauge
end Critical.Shield.Method.Vary
