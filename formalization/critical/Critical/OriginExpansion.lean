import Critical.OriginTapes

/-! The exact four terms in a Fourier coefficient of the measured
variation, using the sampled field, its scale derivative, and the
derivatives of previous insertions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originExpansionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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


namespace Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (p : s.Shot y) (h : s.Room w)
local notation "k₀" => s.grid.firstFace y
local notation "c₀" => h.contact p.bound p.arc

def linearAt (v : Input) (k : I) (z : ℕ → Ω) :=
  -obs k (h.roughJet v z)

def quadraticAt (v : Input) (k : I) (z : ℕ → Ω) :=
  mixedAt (c₀) (h.roughAt z) (h.roughJet v z) k

def residualAt (v : Input) (k : I) (z : ℕ → Ω) :=
  remainderAt (c₀) z v.2.1 v.2.1.1 (h.roughAt z)
    (h.roughJet v z) (h.earlierJet (k₀) v z) k

def responseAt (v : Input) (k : I) (z : ℕ → Ω) :=
  diagonalPart v.2.1 v.2.1.1 k + linearAt h v k z +
    p.quadraticAt h v k z + p.residualAt h v k z

theorem response_ae (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) (k : I) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe (k₀)),
      p.factorAt h k * obs k (p.tangentMap h z v) = p.responseAt h v k z := by
  filter_upwards [h.tangentJet_eq hw p.bound v] with z hz
  change (c₀).base^2/(shortAt (c₀) k)^2 *
    obs k (sandwich (c₀) z v.2.1 (h.tangentJet (k₀) z v)) = _
  rw [hz,h.split_derivative,response_cross (c₀) z v.2.1 v.2.1.1 (h.roughAt z),
    responseAt,linearAt,quadraticAt,residualAt,sub_eq_add_neg]

theorem response_int (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) (k : I) :
    IntegrableOn (p.responseAt h v k) (h.safe (k₀)) ν₀ := by
  have hh := (obs k).integrable_comp (p.finite_tangent h hw v)
  exact (hh.const_mul _).congr (p.response_ae h hw v k)

theorem spectrum_expansion (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ)
    (x : Velocity MatrixData) (k : I) :
    p.spectrum h hw σ x k =
      ∫ z in (h.safe (k₀)), p.responseAt h (forward σ w.2.1.2.1 x) k z ∂ν₀ := by
  let v := forward σ w.2.1.2.1 x
  change p.factorAt h k * (∫ z in (h.safe (k₀)), obs k (p.tangentMap h z v) ∂ν₀) = _
  rw [← integral_const_mul]
  exact integral_congr_ae (p.response_ae h hw v k)

theorem spectrum_cost (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ)
    (x : Velocity MatrixData) (F : I → ℝ) (k : I) :
    let v := forward σ w.2.1.2.1 x
    let D := fun z i => p.responseAt h v i z - F i
    let R := p.spectrum h hw σ x - F
    2*R 0-R k-R (-k) =
      (∫ z in (h.safe (k₀)), 2*D z 0-D z k-D z (-k) ∂ν₀) -
      (1-(ν₀).real (h.safe (k₀)))*(2*F 0-F k-F (-k)) := by
  intro v D R
  let μ := (ν₀).restrict (h.safe (k₀))
  have hi (i : I) : Integrable (fun z => D z i) μ :=
    (p.response_int h hw v i).sub (integrable_const _)
  have he (i : I) : R i = (∫ z, D z i ∂μ) - (1-(ν₀).real (h.safe (k₀)))*F i := by
    change p.spectrum h hw σ x i - F i =
      (∫ z in h.safe (k₀), p.responseAt h v i z - F i ∂ν₀) - _
    rw [spectrum_expansion,integral_sub (p.response_int h hw v i)
      (integrable_const _),setIntegral_const,smul_eq_mul]
    unfold v
    ring
  change _ = (∫ z, 2*D z 0-D z k-D z (-k) ∂μ) - _
  have hh : Integrable (fun z => 2*D z 0-D z k) μ := ((hi 0).const_mul 2).sub (hi k)
  rw [he,he,he,integral_sub hh (hi (-k)),
    integral_sub ((hi 0).const_mul 2) (hi k),integral_const_mul]
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
