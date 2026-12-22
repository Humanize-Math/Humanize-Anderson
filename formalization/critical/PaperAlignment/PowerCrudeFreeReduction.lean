import PaperAlignment.PowerCrudeFreePhysical
import Critical.TransitArcGreenPrice
import Critical.TangentTrialReadings
import Critical.TangentDuoCombine
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeReductionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

theorem free_arc_price_mono {ξ σ N A : ℝ} (hn : 0 ≤ N) (hs : ξ ≤ σ) (D : ℝ) :
    2*(D + reserve N (duoScale N ξ) + Real.exp (-2*A)*duoScale N ξ) ≤
    2*(D + reserve N (duoScale N σ) + Real.exp (-2*A)*duoScale N σ) := by
  have hh : duoScale N ξ ≤ duoScale N σ :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  unfold reserve
  gcongr

/-- Apply the clipping bound at its natural normalization, then enlarge
the estimate to the requested scale without changing the physical direction. -/
theorem SensorSetup.front_unscaled {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
      (-A,x,0) ∈ Plate β J A →
      ∀ {b : ℝ → State} {t v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b t → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b t v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := N^(1/50:ℝ)*σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.rolling A x) P (-A/100) (2*R) →
      ∀ i, ∀ hi : i < Tangent.Radii.count N A θ, ∀ z, Bound ν₀ 128 (d.freeCentered hi X z)
        (2*(d.propagationCost X i x.2.1 + reserve N (duoScale N σ) +
          Real.exp (-2*A)*duoScale N σ)) := by
  have hp := h.front_supplied hcover hsc hB family hnorm hT hh hδ hβ hg
  have hf := h.front_center hcover hsc hB family hnorm hT hh hδ hβ hg
  have hr := h.trial_readings hB family hT hh hδ hβ hg
  filter_upwards [hp,hf,hr] with R hp hf hr
  filter_upwards [hp,hf,hr,eventually_ge_atTop (1:ℝ)] with J hp hf hr hJ
  intro θ hθ ht
  filter_upwards [hp θ hθ ht,hf θ hθ ht] with M hp hf
  obtain ⟨T,hp⟩ := hp
  filter_upwards [hp,hf,hr hθ M,eventually_ge_atTop (64:ℝ),
    Tangent.Radii.regime (le_refl (0:ℝ)) hθ (ht.trans (by norm_num))]
    with N hp hf hr hN hreg
  intro A σ x s d hgood hP b t v L hσ hm hL hl e X H hD hS
  have hsafe : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hg : 0 < x.2.1 := pos_of_mul_pos_left (Real.pi_pos.trans_le hsafe.strength.1)
    (Real.sqrt_nonneg _)
  have hq : x.2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans (coupling_band d.fit hsafe).2
  have hw : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hF := hp d hP hreg hg hq (v:=v) (L:=L) hσ hm hL hl hD hS
  have hS' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  have hread := hr d hP hg hw hS' hF.safe hF.certified X
  obtain ⟨ξ,Q,hξ,hξσ,hmo,hQ,hv,he,hclip,hcase⟩ :=
    ceiling_direction (by linarith only [hN] : 1 ≤ N) d.fit.low hJ hσ hm hL hl
  have hcost : ∀ i ≤ Tangent.Radii.count N A θ,
      d.physicalReadings.D i X ≤ N^(1/50:ℝ)*ξ := by
    rcases hcase with hsame|⟨hc,_,_⟩
    · rw [hsame]; exact hD
    intro i hi
    have h₁ := hread i hi
    change d.physicalReadings.D i X ≤ readingLimit A *
      ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ at h₁
    change ξ = readingLimit A * ‖e‖ at hc
    unfold X at h₁
    rw [crude_forward (d.fit.pos (Nat.zero_le _)) hg e,←hc] at h₁
    exact h₁.trans (le_mul_of_one_le_left hξ.le
      (Real.one_le_rpow d.fit.positive.le (by norm_num)))
  have ht := hf d hgood hP hreg hg hq (v:=v) (L:=Q) hξ hmo hQ hv
  rw [he] at ht
  intro i hi z
  exact (ht hcost hS hclip i hi z).mono (free_arc_price_mono
    (zero_le_one.trans d.fit.positive.le) hξσ _)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
