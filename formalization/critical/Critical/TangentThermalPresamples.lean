import Critical.TangentThermalPrebatch
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalPresamplesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


variable {r n : ℕ} {t : ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem last_interior : indices endIndex < s.grid.k := by
  have he : rtime endIndex < s.grid.logPoint s.grid.k := by
    have hh : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    rw [hh]
    apply (Real.log_lt_iff_lt_exp (d.fit.pos (le_refl _))).mpr
    refine (d.fit.brackets (le_refl _)).2.trans_lt (Real.exp_lt_exp.mpr ?_)
    unfold Tangent.Radii.phase
    rw [sub_self,zero_mul,sub_zero]
    linarith only [s.pos,mul_le_mul_of_nonneg_right d.small s.pos.le]
  have hm := s.scheduled d.fit d.small (le_refl _)
  exact lt_of_le_of_ne hm.bound fun h' => by
    have ha : s.grid.logPoint (indices endIndex) ≤ rtime endIndex := hm.arc.1
    rw [h'] at ha
    exact not_le.mpr he ha

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_exists (h : Regime C N θ) (hj : j+1 < endIndex)
    (hN : 4 ≤ N) (hr : 2 ≤ θ*r)
    (hl : l ≤ indices (j+2)) (ht : t ∈ s.grid.arc l)
    (hu : t ∈ Icc (rtime (j+1)) (rtime (j+2))) (p : Ends)
    {z : ℕ → Ω} (hz : z ∉ d.outage n r) (hS : z ∈ (h₀).safe l) :
    ∃ k : Fin (2*n*r+1), z ∈ d.panelEvent hj n r l t p k := by
  by_cases hn : j < 2*n*r
  · refine ⟨0,?_⟩
    simp only [panelEvent,if_pos hn]
    exact ⟨hS,hz⟩
  have hf : l ≤ indices endIndex := hl.trans (d.level_le (le_refl _) hj h)
  obtain ⟨i,hi,hi',he⟩ := d.near_selection h hj hN hr (le_of_not_gt hn) hu
    (hf.trans_lt d.last_interior) ht hf p (not_not.mp hz)
  let k : Fin (2*n*r+1) := ⟨j-i,by omega⟩
  refine ⟨k,?_⟩
  simp only [panelEvent,if_neg hn]
  refine ⟨⟨hS,hz⟩,?_⟩
  have he' : j-k.val = i := by unfold k;dsimp;omega
  simp only [Set.mem_setOf, he']
  exact he

theorem paid_panels (r : ℕ) :
    ∀ᶠ A : ℝ in atTop, ∀ {H S : ℝ}, 0 ≤ H → 0 < S → S ≤ 1 →
      ((r:ℝ)+1)*(A^(oldPower r)*H/S^3 + Real.exp (A/4000)*H/S^3)+H ≤
        Real.exp (A/2000)*H/S^3 := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(oldPower r):ℝ) (1/4000) (by norm_num)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)),
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4000))).eventually
      (eventually_ge_atTop (2*((r:ℝ)+1)+1)),
    eventually_ge_atTop (0:ℝ)] with A ha hb hA H S hh hs hu
  rw [Real.rpow_natCast,show -(1/4000)*A = -(A/4000) by ring,Real.exp_neg,
    ←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at ha
  change 2*((r:ℝ)+1)+1 ≤ Real.exp (A/4000) at hb
  calc
    _ ≤ ((r:ℝ)+1)*(Real.exp (A/4000)*H/S^3 + Real.exp (A/4000)*H/S^3)+
          Real.exp (A/4000)*H/S^3 := by
      gcongr
      exact (le_mul_of_one_le_left hh (Real.one_le_exp_iff.mpr (by positivity))).trans
        (le_div_self (by positivity) (by positivity) (pow_le_one₀ hs.le hu))
    _ = (2*((r:ℝ)+1)+1)*Real.exp (A/4000)*H/S^3 := by ring
    _ ≤ Real.exp (A/4000)*Real.exp (A/4000)*H/S^3 := by gcongr
    _ = _ := by rw [← Real.exp_add,show A/4000 + A/4000 = A/2000 by ring]

end Board
end Gauge
end Critical.Shield.Method.Vary
