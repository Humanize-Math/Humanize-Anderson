import Critical.SpatialRestartRecess
import Critical.SpatialRestartProportion
import Critical.SpatialRestartInstall
import Critical.AnnulusFrozenStages
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartEnsembleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
set_option Elab.async false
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

variable {i l n f o : ℕ} {η ε D κ c : ℝ}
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




local instance spatialRestartEnsembleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartEnsembleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartEnsembleVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

local notation "Rk" => A^2*rad k
variable {d} {x : UnitTorus} {z : ℕ → Ω}
namespace Clearing

theorem combined {hk : k ≤ endIndex} {S : Finset ℕ}
    (hs : ∀ i ∈ S, i ≤ k)
    (h : ∀ i, ∀ hi : i ∈ S, Watched d hk (hs i hi) X x E ρ a₁ a₂ ε) :
    d.WindowDifference hk X x S E ρ (S.card*a₁) (S.card*a₂) (S.card*ε) := by
  classical
  unfold Watched at h
  choose! Y hY hz using h
  have hh := Allowance.finite_window S Y hY
  rw [mul_zero] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr hz] with z hq hsafe he i hi hik ha p hp
  refine (hq i hi hsafe he ha p hp).trans ?_
  have hl := Finset.single_le_sum (f:=fun r => ‖Y r z‖) (fun _ _ => norm_nonneg _) hi
  exact mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (Shot.factor_pos A (r₀) w.2.1.2.1 X).le

theorem cover (hj : j < endIndex) (hk : k ≤ j) (g : Regime C N θ)
    (hs : d.DecisionSignals) (hr : d.SlotReady X)
    {χ : ℝ} (hc : historyExponent m+60 ≤ c) (h : d.FrozenSurvey (j+1) f n u χ c E) :
    ∃ F, MeasurableSet F ∧ (ν₀).real F ≤ Real.exp (-256*((historyExponent m+63)*A)) ∧
      (∀ z ∉ F, z ∈ (h₀).safe (ind k)) ∧
      (∀ z ∉ F, Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
        (ind (k+1)) n (window) A) ∧
      (∀ z ∉ F, Cloud.CompactPast s.grid (fun r => (h₀).frozenMask r z)
        (ind k) n (window) A) := by
  have hks := d.restart_level_open (hk.trans hj.le)
  obtain ⟨hpri,_⟩ := hr.2 k (hk.trans hj.le)
  let F := E ∪ ((h₀).safe (ind k))ᶜ
  have hu : ∀ z ∉ F, z ∈ (h₀).safe (ind k) := fun _ hz =>
    not_not.mp fun hy => hz (Or.inr hy)
  have he (z) (hz : z ∉ F) := h.compact z (fun he => hz (Or.inl he))
  refine ⟨F,h.measurable.union ((h₀).safe_meas hks.le).compl,?_,hu,?_,?_⟩
  · have hh := (measureReal_union_le _ _).trans (add_le_add h.tail hpri)
    let L := -256*((historyExponent m+64)*A)
    have h₁ : -256*((c+11)*A) ≤ L := by
      unfold L
      linarith only [mul_le_mul_of_nonneg_right
        (show historyExponent m+64 ≤ c+11 by linarith) s.pos.le]
    have h₂ : -256*((historyExponent m+90)*A) ≤ L := by
      unfold L
      linarith only [s.pos]
    refine hh.trans ((add_le_add (Real.exp_le_exp.mpr h₁) (Real.exp_le_exp.mpr h₂)).trans ?_)
    rw [←two_mul]
    have hv : 2 ≤ Real.exp A := by linarith only [s.large,Real.add_one_le_exp A]
    refine (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    unfold L
    linarith only [s.pos]
  · intro z hz a ha ha' y
    obtain ⟨U,hU,hh⟩ := he z hz a (ha.trans (d.level_le hj (Nat.succ_le_succ hk) g)) ha' y
    refine ⟨U,hU,?_⟩
    intro v hv ht b hb hm
    change (h₀).mask v z b ≠ 0 at hm
    rw [hs.mask (hv.trans ha') z] at hm
    exact hh v hv ht b hb hm
  · intro z hz a ha
    exact he z hz a (ha.trans (d.level_le hj (Nat.le_succ_of_le hk) g))

end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
