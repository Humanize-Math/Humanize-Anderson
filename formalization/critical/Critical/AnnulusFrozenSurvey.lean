import Critical.AnnulusFrozenNative
import Critical.AnnulusFrozenStages
import Critical.AnnulusBallStats

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenSurveyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frozen_survey {χ : ℝ} (hj : 0 < J) (hr : 0 < R)
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hχ : 0 < χ) (hn : 0 < n)
    (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (h : ∀ f : ℕ, FrozenNative W φ m B (2*J) (2*(2*R)) n f χ
      (256*((u+1)+2)) (256*(c+11))) :
    ∃ n' : ℕ, 0 < n' ∧ ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.lockedRolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {k}, k ≤ Tangent.Radii.count N A θ →
      d.FrozenSurvey k f n' u χ c
        (d.room.self_of_nhds.frozenCloud (level s N θ k) n' (f+2+2*(4*n'))) := by
  obtain ⟨T,ht⟩ := lag_step (W:=W) (φ:=φ) (B:=B) m
  let n' := (2*(2^T+2)+1)^4*n+T
  refine ⟨n',by unfold n'; positivity,?_⟩
  intro f
  let b := f+2+2*(4*n')
  have hs := (h b).rolling hj (by positivity) hχ.le (by positivity) (by positivity) hg
  filter_upwards [ht,hs] with A he ha N θ M s w d hp hu k hk
  let a := d.room.self_of_nhds
  let p := s.scheduled d.fit d.small hk
  have hy := d.radius_upper hk
  have hA := s.pos
  have hx : -A/100 < -β*(A+1) := by
    linarith only [s.large,mul_le_mul_of_nonneg_right hβ (by linarith only [hA] : 0 ≤ A+1)]
  have hz : s.Shot (-A/100) :=
    p.discounted_shot hβ le_rfl (by linarith only [hA]) hy
  have hs' := ha hz d.room hp le_rfl hx hu
  have hl : level s N θ k ≤ s.grid.firstFace (-A/100) := s.grid.first_le (hy.trans hz.arc.2)
  refine ⟨?_,a.frozenCloud_meas _ _ _,?_,fun _ hn => of_not_not hn,?_⟩
  · intro l hlevel i
    exact (hs'.active l (hlevel.trans_le hl) i).trans
      (Real.exp_le_exp.mpr (by linarith only [hA]))
  · obtain ⟨i,hi,hv,hi',hy',_⟩ := he hz le_rfl
    have hi₀ : i < s.grid.firstFace (-A/100) := by
      refine lt_of_not_ge fun hle => ?_
      exact (not_le.mpr hy') (hz.arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ (hle.trans (Nat.le_succ _)))))
    refine (measureReal_mono ?_).trans ((hs'.rare i hi₀).trans_eq ?_)
    · intro z hz' h'
      exact hz' (Cloud.CompactPast.spill h' (by omega) (hl.trans hv) hi')
    congr 1
    ring
  · exact fun l hlevel => hs'.cells l (hlevel.trans_le hl)

end Board
end Gauge
end Critical.Shield.Method.Vary
