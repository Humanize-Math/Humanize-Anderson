import Critical.AnnulusFreeCrudeSteps
import Critical.AnnulusFreeCrudeGood
import Critical.AnnulusFreeGradientSample
import Critical.TangentDuoSpinColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeModelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical


open Channel Local Lattice FreeSum Even Metric Shot Room
open Tangent.Radii
open Lifts (MatrixData)
local notation "Atom" => UnitTorus × UnitTorus
local notation "Column" => Tangent.Match.Velocity MatrixData
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {θ H D₀ κ δ : ℝ} {E : Set (ℕ → Ω)}

namespace Board
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ
local notation "h₀" => d.room.self_of_nhds
local notation "k₀" => level s N θ i
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)

def CrudeSlices (hi : i ≤ endIndex) (X : Column) (δ H : ℝ) : Prop :=
  (∀ᵐ z ∂ν₀, (d.motion hi X).perturb.average volume z =
      ∑ j ∈ Finset.range i, crudeSlice (d.motion hi X).perturb j z) ∧
  (∀ j < i, ∀ b : Seed.Cover (rad i), ∀ l,
      Capped ν₀ 128 (fun z => crudeCell b l
        (Shot.factor A (rad 0) w.2.1.2.1 X • crudeSlice (d.motion hi X).perturb j z))
        (N^δ/w.2.1.2.1 * (rad i/rad j)^2 * (d.physicalReadings.D j X + H)))

def CrudeJump (K : ℝ) (hi : i ≤ endIndex) (X : Column) (δ H : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(Board.frozenExponent q m.H K*A))) ∧
    ∀ p : Atom, Capped ((ν₀).restrict ((h₀).safe (k₀) ∩ Eᶜ)) 128
      (fun z => Reading.jump (d.site hi) z (d.U hi X (k₀) z) p)
      (N^δ * ∑ j ∈ Finset.range i, (rad i/rad j)^2 * (d.physicalReadings.D j X + H))

end Board

namespace FlatBoard
variable {h : s.Room w} (b : FlatBoard h θ D₀)
local notation "rad" => b.grid.scale
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "kl" => fun j => s.grid.firstFace (b.grid.atTime j)
local notation "last" => s.grid.firstFace (-β*A)

def CrudeSlices (i : ℕ) (X : Column) (δ H : ℝ) : Prop :=
  (∀ᵐ z ∂ν₀, (b.terminalMotion i X).perturb.average volume z =
      ∑ j ∈ Finset.range i, crudeSlice (b.terminalMotion i X).perturb j z) ∧
  (∀ j < i, ∀ a : Seed.Cover (rad i), ∀ l,
      Capped ν₀ 128 (fun z => crudeCell a l
        (Shot.factor A (r₀) w.2.1.2.1 X • crudeSlice (b.terminalMotion i X).perturb j z))
        (A^δ/w.2.1.2.1 * (rad i/rad j)^2 * (b.terminalRows.D j X + H)))

def CrudeJump (K : ℝ) (i : ℕ) (X : Column) (δ H : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(Board.frozenExponent q m.H K*A))) ∧
    ∀ p : Atom, Capped ((ν₀).restrict (h.safe ((kl) i) ∩ Eᶜ)) 128
      (fun z => Reading.jump (b.front i) z
        (b.terminalValue i X (b.terminalWalk X i) ((kl) i) z) p)
      (A^δ * ∑ j ∈ Finset.range i, (rad i/rad j)^2 * (b.terminalRows.D j X + H))

end FlatBoard

namespace Room
open Board Alarm.OffBall

theorem jump_sums {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ N : ℝ in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {x : State}
      (d : Gauge.Board s (-A,x,0) N θ M),
      (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → Through (s.sample x) P (-β*A) (2*R) →
      (∀ {i : ℕ} (hi : i ≤ Tangent.Radii.count N A θ) (X : Column) {H : ℝ},
        d.CrudeSlices hi X (δ/3) H → d.CrudeJump K hi X δ H) ∧
      (∀ {D₀ : ℝ} (b : FlatBoard d.room.self_of_nhds θ D₀) {i : ℕ},
        i ≤ b.grid.part.count → ∀ (X : Column) {H : ℝ},
        b.CrudeSlices i X (δ/3) H → b.CrudeJump K i X δ H) := by
  filter_upwards [jump_good g hB family hT hh hδ hβ] with R hR
  filter_upwards [hR] with J hJ
  intro δ hp
  obtain ⟨κ,hk,hj⟩ := hJ (show 0 < δ/3 by positivity)
  have he : Tendsto (fun N => Real.exp (Real.log N/100)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hj.and ((history_packing κ hp).and
    (he.eventually (eventually_ge_atTop (2*φ.radius)))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (100:ℝ),
    eventually_ge_atTop (1/β)] with N hT hN hβ' A θ M s x d hw hg hrun
  let h := d.room.self_of_nhds
  constructor
  · intro i hi X H hu
    obtain ⟨hj,hc,hφ⟩ := ht N hT
    have hr := d.fit.pos hi
    have hv := (d.exposure_radius hw hi hN hφ).2.2.1
    have hx : Real.log (Tangent.Radii.radius N A θ i) ≤ -β*A := (d.radius_upper hi).trans
      (by linarith only [mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos])
    obtain ⟨E,hE,hE',h₁⟩ := hj d.fit.low d.fit.high h (s.scheduled d.fit d.small hi)
      hx hw hg hrun (by rwa [Real.exp_log hr])
    rw [Real.exp_log hr] at h₁
    exact ⟨E,hE,hE',d.crude_steps hi X hg hk hc hE h₁ hu.1 hu.2⟩
  intro D₀ b i hi X H hu
  obtain ⟨hj,hc,hφ⟩ := ht A (hT.trans d.fit.low)
  have ha : 1 ≤ β*A := (div_le_iff₀' q.beta).mp (hβ'.trans d.fit.low)
  have hv := (b.spin_radii hw.1 ha hφ i).2.2
  obtain ⟨E,hE,hE',h₁⟩ := hj (le_refl A) (by linarith only [s.pos]) h (s.flat_shot b.grid i)
    (b.grid.interval i).2 hw hg hrun hv
  exact ⟨E,hE,hE',b.crude_steps hi X hg hk hc hE h₁ hu.1 hu.2⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
