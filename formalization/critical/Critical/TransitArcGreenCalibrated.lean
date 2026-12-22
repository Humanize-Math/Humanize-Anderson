import Critical.TangentDuoCrudeLimit
import Critical.TransitArcGreenRoutes
import Critical.TransitArcGreenShelterFree
import Critical.AnnulusPowerKernel
import Critical.TangentDuoSpinMeasured
import Critical.AnnulusFreeMaterialFits

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance greenCalibratedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}

open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}

open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0

variable {C₀ K₀ : ℝ}

open TwoLoop.Return.Difference
local notation "rtime" => Tangent.Radii.radius N M θ
open scoped ENNReal


open Cubic.Feed (duoScale)

open FreeSum Tangent.Match

theorem SensorSetup.paired_calibrated {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ D₀ in atTop,
    ∀ f d₀ C₀ K₀ H : ℝ, 0 < f → f ≤ β/32 → 0 ≤ C₀ →
    ∀ᶠ N in atTop, RareVolume N → ∀ {A σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
      p.good = d.room.self_of_nhds.safe (s.grid.firstFace (-β*A)) →
      d.FilteredAtEnd →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      (e = 0 ∨ σ ≤ readingLimit A*‖e‖) →
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ N^(1/50:ℝ)*σ) →
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N σ f d₀ →
      d.ActualRows p e σ C₀ K₀ H →
      (∀ i, ∀ hi : i < p.grid.part.count, (∀ k ≤ i, p.terminalRows.D k Y ≤ N^(1/50:ℝ)*σ) →
        p.SpinSheet hi Y (b r).2.1 (duoScale N σ) ∧ p.SpinNear hi Y (duoScale N σ)) →
      d.PairedSamples p e σ := by
  have hf := h.front_free hcover hsc hB family hnorm hT hh hδ hβ hg
  obtain ⟨hgrad,hpat⟩ := h.terminal_samples16 hB family hT hh hδ hβ
  have ht := h.spin_sampled hcover hsc hB family hnorm hT hh hδ hβ hg
    (sensor_jets W φ m B) family.moving hgrad hpat (h.terminal_kernel16 hB family hT hh hδ hβ)
  filter_upwards [hf,ht] with R hf ht
  filter_upwards [hf,ht,eventually_ge_atTop (0:ℝ)] with J hf ht hJ
  intro θ hθ hu
  filter_upwards [hf θ hθ hu] with M hf
  filter_upwards [ht θ hθ hu] with D₀ ht
  intro f d₀ C₀ K₀ H hpf hfc hC₀
  have hε : 16*θ ≤ 1/50 := by linarith only [hu]
  filter_upwards [hf,ht (1/50) hε le_rfl (max 1 Reading.charge) f d₀
    (le_max_left _ _) (le_max_right _ _) hpf hfc C₀ K₀ H hC₀,
    Tangent.Radii.regime (le_refl 0) hθ (hu.trans (by norm_num))] with N hf ht hr
  intro hvol A σ u₀ r v s b L d p hd hp hfil hpath hi hx fr hs hL hmass hsl
    e X Y hscaled hearly hprob hrow htest
  have hg' := (hpath.scalar hi hx fr d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans (coupling_band d.fit hx).2
  have hroll : Through (s.rolling A (b r)) P (-A/100) (2*R) := by
    have hcut : -A/100 < -β*A := by
      linarith only [s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le]
    apply (s.through s (b r) le_rfl rfl hcut).mpr
    intro i hi' t ht₀ _
    linarith only [hi.bound i hi' t ht₀,abs_nonneg (heightAt (s.sample (b r)) P i t)]
  have hline : d.SensorLine :=
    ⟨fun _ h' => d.room.self_of_nhds.rate_sensor h',
      fun l h' => d.room.self_of_nhds.contact_sensor h'.le (s.grid.arc_right l)⟩
  refine ⟨hf hvol d hfil hd (plate_grow hJ hx) hr hg' hq (v:=v) (L:=L) hs hmass hL hsl
    hearly hroll hscaled,?_⟩
  refine (ht d p hp d.physical_rates d.sensor_signals hline hpath hi hx fr
    (v:=v) (L:=L) hs hL hmass hsl ?_ hprob hrow htest).2
  rw [Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg']
  rcases hscaled with hzero|hbound
  · left
    change e = 0 at hzero
    change ((0:ℝ),e,(0:State)) = 0
    rw [hzero]
    rfl
  right
  exact hbound.trans (mul_le_mul_of_nonneg_left
    ((norm_fst_le (e,(0:State))).trans (norm_snd_le ((0:ℝ),e,(0:State)))) (readingLimit_pos _).le)

end Board
end Gauge
end Critical.Shield.Method.Vary
