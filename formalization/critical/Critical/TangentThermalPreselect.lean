import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSelectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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


open RealAxis.HeatSymbol

def historyWidth (r : ℕ) := 4*(r+2)+1
variable {r n k : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem fee_ratio (h : Regime C N θ) (hj : j+2 ≤ endIndex)
    (hi : i ≤ j) (hi' : j ≤ i+r)
    {t : ℝ} (ht : t ∈ Icc (rtime (j+1)) (rtime (j+2))) :
    4*(d.site (hi.trans (by omega))).S ≤ radiusTime t ∧
      radiusTime t ≤ A^(4*(r+2))*(d.site (hi.trans (by omega))).S := by
  have hj' : j ≤ endIndex := by omega
  have hv := (d.double_step h hj ht).1
  rw [d.site_time] at hv ⊢
  constructor
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (d.fit.pos (hi.trans hj')).le (d.fit.site_le h hi hj') 2) (by norm_num : (0:ℝ) ≤ 4)).trans hv
  have hu := (Real.le_log_iff_exp_le (d.fit.pos hj)).mp ht.2
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 2).trans
    ((d.fit.site_ratio h (show i ≤ j+2 by omega) hj).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low)
        (Nat.mul_le_mul_left 4 (show j+2-i ≤ r+2 by omega))) (sq_nonneg _)))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem nearby_face (h : Regime C N θ) (hj : j+2 ≤ endIndex)
    (hi : i ≤ j) (hi' : j ≤ i+r)
    {t : ℝ} (ht : t ∈ Icc (rtime (j+1)) (rtime (j+2)))
    (hl : l < s.grid.k) (hu : t ∈ s.grid.arc l) :
    s.grid.t (l+1) ≤ A^(historyWidth r) * rad i^2 := by
  have hv := (d.fee_ratio h hj hi hi' ht).2
  rw [d.site_time] at hv
  have hw := (s.grid.onArc hl.le hu).before
  change s.grid.t l ≤ time (-t) at hw
  rw [time,neg_neg] at hw
  have hh : 1 + q.setup.g ≤ A := by linarith only [q.setup.step,q.setup.small,s.large]
  rw [historyWidth,pow_succ,mul_comm (A^_),mul_assoc]
  exact (s.grid.step l hl).2.trans (mul_le_mul hh (hw.trans hv) (s.grid.pos _).le s.pos.le)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem near_selection (h : Regime C N θ) (hj : j+2 ≤ endIndex)
    (hN : 4 ≤ N) (hr : 2 ≤ θ*r) (hn : 2*n*r ≤ j)
    {t : ℝ} (ht : t ∈ Icc (rtime (j+1)) (rtime (j+2)))
    (hl : l < s.grid.k) (hu : t ∈ s.grid.arc l) (hk : l ≤ k)
    (p : Ends) {z : ℕ → Ω}
    (hz : Cloud.CompactPast s.grid (fun r => (h₀).mask r z) k n (historyWidth (2*n*r)) A) :
    ∃ i, ∃ hi : i ≤ j, j ≤ i + 2*n*r ∧ d.absent (hi.trans (by omega)) l t p z := by
  let pick := fun a : Fin (2*n+1) => j-a.val*r
  have hp (a) : pick a ≤ j := Nat.sub_le _ _
  have hs (a : Fin (2*n+1)) : j ≤ pick a+2*n*r := by
    have hh := Nat.mul_le_mul_right r (show a.val ≤ 2*n from Nat.le_of_lt_succ a.isLt)
    unfold pick
    omega
  have he (a) : pick a ≤ endIndex := (hp a).trans (by omega)
  have he' : Real.exp t ≤ Real.sqrt (s.grid.t (l+1)) := by
    have hw := hu.2
    have hh : time (-t) ≤ time (-(s.grid.logPoint (l+1))) := by
      rw [time,time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hw) 2
    rw [s.grid.logPoint_time,min_eq_left hl,time,neg_neg] at hh
    exact (Real.le_sqrt (Real.exp_pos _).le (s.grid.pos _).le).mpr hh
  have hf (a b : Fin (2*n+1)) (hab : a < b) : A^2*rad (pick b)^2 ≤ rad (pick a)^2 := by
    have hm := Nat.mul_le_mul_right r (show a.val+1 ≤ b.val from hab)
    have hk' := Nat.mul_le_mul_right r (show b.val ≤ 2*n from Nat.le_of_lt_succ b.isLt)
    rw [Nat.succ_mul] at hm
    exact d.fit.stride hN hr (by unfold pick;omega) (he a)
  have hd (a g) (ha : indices (pick a) ≤ g) (hg : g < l) :
      rad (pick a)^2 ≤ s.grid.t (g+1) := by
    have hw := (s.scheduled d.fit d.small (he a)).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ ha))
    have hh : time (-(rtime (pick a))) ≤ time (-(s.grid.logPoint (g+1))) := by
      rw [time,time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hw) 2
    rw [s.grid.logPoint_time,min_eq_left (show g+1 ≤ s.grid.k by omega),time,neg_neg,
      Real.exp_log (d.fit.pos (he a))] at hh
    exact hh
  obtain ⟨a,ha⟩ := (h₀).choose_earlier hl hk he' p
    (fun a => indices (pick a)) (fun a => rad (pick a)^2)
    (fun a => sq_pos_of_pos (d.fit.pos (he a))) hf
    (fun a => d.nearby_face h hj (hp a) (hs a) ht hl hu) hd hz
  refine ⟨pick a,hp a,hs a,?_⟩
  rw [absent,d.site_time]
  exact ha

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem absent_meas (hi : i ≤ endIndex) (l : ℕ) (t : ℝ) (p : Ends) :
    MeasurableSet {z | d.absent hi l t p z} := by
  let S := fun x => {z | (h₀).Vacant z x (A^2*Real.exp t)
    (2*((d.site hi).S/16)) (indices i) l}
  have hh : {z | d.absent hi l t p z} = S p.1 ∩ S p.2 := by
    ext z
    constructor
    · exact fun hz => ⟨hz p.1 (.inl rfl),hz p.2 (.inr rfl)⟩
    rintro ⟨h₁,h₂⟩ y (rfl|rfl)
    · exact h₁
    · exact h₂
  rw [hh]
  exact ((h₀).vacant_meas _ _ _ _ _).inter ((h₀).vacant_meas _ _ _ _ _)

end Board
end Gauge
end Critical.Shield.Method.Vary
