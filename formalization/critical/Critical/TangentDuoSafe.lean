import Critical.TangentDuoResponse
import Critical.SpatialRestartExclusion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTerminalSafeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 160000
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



variable {h : s.Room w} {D₀ : ℝ}


open Alarm.Selection Alarm.OffBall

/-- At the original physical input there is no need to change the floor of
the cutoff. This includes the very last shortened interval. -/
theorem terminal_safe {Y : ℝ} (hY : 0 ≤ Y) (d : Family m) (hh : 103 < m.H)
    (hb : 0 < B) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hclip : Clipping W φ (Y+2) (B/2))
    (hp : Screens W φ m 2 B (Y+13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A}
      {x : State} (h : s.Room (-A,x,0)), Trajectory.Body.Safe β J A x →
      Through (s.sample x) P (-β*A) R →
        ∀ l ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe l)ᶜ ≤ Real.exp (-(Y+2)*A) := by
  filter_upwards [guarded_cores hY d hh hb hδ hu hT hp] with R hc
  filter_upwards [hc] with J hc
  obtain ⟨T,hT'⟩ := hclip
  filter_upwards [hc,eventually_ge_atTop |q.setup.loss.K|,eventually_ge_atTop T]
    with A ha hA ht s x h hs hy l hl
  have he : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ : s.grid.logPoint 0 ≤ -β*A := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq he
  have hq := s.grid.first_spec he₀ he.ge
  have p : s.Shot (-β*A) := ⟨hq.1,hq.2⟩
  specialize ha s (le_refl A) h
  rw [show -(-A,x,(0:State)).1 = A from neg_neg A] at ha
  have hv : h.Exclusion (s.grid.firstFace (-β*A)) Y := ha s le_rfl rfl hs p le_rfl hy
  have hsub : (h.safe l)ᶜ ⊆ (h.safe (s.grid.firstFace (-β*A)))ᶜ :=
    compl_subset_compl.mpr (Shot.later_safe h hl)
  refine (measureReal_mono (μ:=ν₀) hsub).trans (h.safe_price (D:=Y) p.bound hA ?_ hv)
  have hL : A ≤ h.data.i.length := (neg_neg A).ge.trans (record_length h.pos x).ge
  have hc' := hT' _ (ht.trans hL) h.data.size.strength
  refine hc'.trans (Real.exp_le_exp.mpr ?_)
  rw [show Y+2+1 = Y+3 by ring]
  exact mul_le_mul_of_nonpos_left hL (by linarith only [hY])

end Gauge
end Critical.Shield.Method.Vary
