import Critical.AnnulusFreeGradientGrown
import Critical.AnnulusPowerInverse
import Critical.TransitFixedRitz
import Critical.SpatialFourthReady

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance physicalColumnsSensorColumnsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}


theorem radial_sensors (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k), let r := Real.sqrt (s.grid.t (j+1))
      ∀ {κ : ℝ}, κ ≤ b → ∀ z x i,
        ‖weightedColumn κ r x (h.selected hj z ((m.probes r).p i x))‖ ≤ C*r^2 := by
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨c,hc,charge⟩ := Decay.Cone.weighted_inverse hd hD' zero_lt_one hα
  refine ⟨c/8,2/(10*q.setup.δ)*max K 0,by positivity,by positivity,?_⟩
  have hπ : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Real.pi*r ≤ 1 :=
    (show ∀ᶠ r in 𝓝 (0:ℝ), 2*Real.pi*r ≤ 1 from
      (continuous_const.mul continuous_id).continuousAt.eventually
        (ge_mem_nhds (show (2*Real.pi)*(0:ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [meshes (hπ.and hp) q.setup] with A hA s w h j hj r κ hk z x i
  obtain ⟨hπ,hloc⟩ := hA s.grid j hj
  let G := Frozen.matrix (10*q.setup.δ)
  have hG : matrixCube G (1/8) := Frozen.cube hd q.setup.small
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have hu : r ≤ 1 := Real.sqrt_le_one.mpr (s.grid.unit _ hj)
  have ht : r^2 = s.grid.t (j+1) := Real.sq_sqrt (s.grid.pos _).le
  have hv : Decay.Prepared ((h.frozenStage j).V (restore W z)) r (max heatCost D) :=
    Decay.Prepared.mono (h.frozen_decay hj z hr ((s.grid.step j hj).1.trans_eq ht.symm))
      (le_max_left _ D)
  have ha : Decay.KernelCost (matrixHeat G hG) r α (max heatCost D) := by
    intro ψ κ hψ hκ
    exact (hmat hG hr hu hπ hψ hκ).mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have hg : Screen.Lower (matrixHeat G hG) (Screen.form ((h.frozenStage j).A (restore W z))) (r^2)
      (10*q.setup.δ) := by rw [ht]; exact h.frozen_above.lower (s.grid.pos _) (h.frozen_gap hj z)
  have h' : IsDomainInverse (Local.op (matrixHeat G hG) ((h.frozenStage j).A (restore W z))
      (r^2)) (h.selected hj z) := by
    rw [ht]
    exact Frozen.Reference.inverse h hj z h.frozen_above
  have hw := charge hr hu (h.frozenStage j) (restore W z) h.cube (h.frozen_stage_principal j)
    hv (matrixHeat G hG) ha hg h' x ((m.probes r).p i x)
  refine (weightedColumn_reverse hr hu hc.le (show 3*κ ≤ 2*c/3 by linarith) x _).trans
    (hw.trans ?_)
  rw [mul_right_comm _ (max K 0)]
  exact mul_le_mul_of_nonneg_left ((hloc x i).trans (le_max_left _ _)) (by positivity)

end Gauge.Room
end Critical.Shield.Method.Vary
