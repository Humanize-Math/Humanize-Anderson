import PaperAlignment.PowerLensImmediatePaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediatePostulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


variable {D₀ D₁ : Set (ℕ → Ω)} {o : ℕ}

def CurrentPaid (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (j : ℕ) (e : s.Shot y) (C : ℝ) (v o : ℕ) (D₀ D₁ E : Set (ℕ → Ω)) :=
  ∀ (u : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.ScaleGate y (T l)) →
    let μ := (ν₀).restrict ((d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) ∩ (⋃ l ∈ I, T l))
    ∀ {k}, j ≤ k → k ≤ j+1 → ∀ hk : k ≤ endIndex,
      Bound (μ.restrict (d.good ∩ D₀ᶜ ∩ D₁ᶜ)) 128 (d.shortRowEntry hσ hk X e.bound e.arc u)
        (C*((A^v)⁻¹*d.mildFullMajor hσ X H j))

theorem immediate_post
    (hk : 0 < κ) (hQ : 0 ≤ d.mildFullMajor hσ X H j) (hg : MeasurableSet d.good)
    (h₁ : MeasurableSet D₀) (h₂ : MeasurableSet D₁)
    (hp : d.BeforeRecent hσ X H j e C v o D₀ D₁ E)
    (hr : d.RecentPaid hσ X H j e v o ((h₀).safe (obs) ∩ Eᶜ) κ) :
    d.CurrentPaid hσ X H j e (C+1) v o D₀ D₁ E := by
  intro u ι I T hI hT μ k hjk hk' hk₀
  obtain ⟨V,hV,hV'⟩ := hp u I T hI hT
  have he : Real.exp (-κ*(dist u.1 u.2/Real.exp y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le)
      (div_nonneg dist_nonneg (Real.exp_pos _).le))
  have hs : MeasurableSet (d.good ∩ D₀ᶜ ∩ D₁ᶜ) := (hg.inter h₁.compl).inter h₂.compl
  have hA := s.pos
  have hW := (hr u I T hI hT hjk hk').norm.mono (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hQ he) (by positivity))
  rw [add_mul,one_mul]
  refine ((hV.add hW (by decide)).mono_measure Measure.restrict_le_self).major
    (d.shortRow_measured hσ hk₀ X e.bound e.arc u).restrict.restrict ?_
  filter_upwards [ae_mono Measure.restrict_le_self hV',ae_restrict_mem (μ:=μ) hs]
    with z hz hz'
  have hx := norm_add_le (d.shortRowEntry hσ hk₀ X e.bound e.arc u z -
    d.RecentVelocity hσ e k X u z) (d.RecentVelocity hσ e k X u z)
  rw [sub_add_cancel] at hx
  exact hx.trans ((add_le_add
    (hz hz'.1.1 hz'.1.2 hz'.2 hjk hk₀) le_rfl).trans (Real.le_norm_self _))


end Board
end Gauge
end Critical.Shield.Method.Vary
end
