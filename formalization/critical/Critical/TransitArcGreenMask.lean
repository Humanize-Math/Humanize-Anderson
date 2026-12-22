import Critical.TransitArcGreenExterior
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room


set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Even.Pieces Alarm.OffBall.Collar
open Metric
variable {ρ r : ℝ} {y : UnitTorus}
local notation "pair₀" => ((ℕ → Ω) × (ℕ → Ω))
local notation "law₀" => Board.insideRefresh W y ρ

variable (h : s.Room w)
local notation "tape₀" => m.restoredTape W φ h.data.i s.grid j
local notation "rj" => Real.sqrt (s.grid.t (j+1))
local notation "n₀" => (⌊A⌋₊:ℝ)

omit [Nonempty Ω] [StandardBorelSpace Ω] in
theorem mask_match {z z' : ℕ → Ω} (x : UnitTorus)
    (ht : matchOn j (tape₀ z) (tape₀ z') x (m.cost s.grid (n₀) (j+1))) :
    h.mask j z x = h.mask j z' x := by
  have hn : 1 ≤ (n₀) := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast;linarith only [s.large]))
  have hc : 0 ≤ m.cost s.grid (n₀) (j+1) := Finset.sum_nonneg fun l _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (l+1))))
  have hx (l) := ht l x (mem_closedBall_self hc)
  apply m.mask_local W s.grid h.symbol hn j (h.stage j) (R:=0) (x:=x)
    (u:=restore W z) (v:=restore W z')
  · rw [← h.play_eq,← h.play_eq]
    intro f hf
    have hh : matchOn j (tape₀ z) (tape₀ z') x
        (0 + m.reach (n₀) (rj) + m.cost s.grid (n₀) j) := by
      rwa [zero_add,add_comm (m.reach _ _),←m.cost_step]
    have he : (h.play j j).V (tape₀ z) f = (h.play j j).V (tape₀ z') f :=
      m.interior_action h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 j hn j hh _ hf
    have hu : (h.play j j).A (tape₀ z) f = (h.play j j).A (tape₀ z') f :=
      congrArg (fun y => (h.play j j).ref.D f + y) he
    change Screen.form ((h.play j j).A (tape₀ z)) f =
      Screen.form ((h.play j j).A (tape₀ z')) f
    rw [Screen.form,Screen.form,hu]
  · rw [dist_self,zero_add]
    exact Real.sqrt_nonneg _
  rw [← m.jitter_data W φ h.data.i s.grid j le_rfl,
    ← m.jitter_data W φ h.data.i s.grid j le_rfl]
  change jitter s.grid j (n₀) j (tape₀ z) x = jitter s.grid j (n₀) j (tape₀ z') x
  simp only [jitter,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hx]

omit [Nonempty Ω] in
theorem exterior_mask (hj : j < s.grid.k)
    (hr : ρ + m.padding φ h.data.i s.grid j + m.cost s.grid (n₀) (j+1) < r) :
    ∀ᵐ z ∂(law₀), ∀ x : UnitTorus, r ≤ dist x y → h.mask j z.1 x = h.mask j z.2 x := by
  have he := h.exterior_match (y:=y) hj (lt_sub_iff_add_lt.mpr hr)
  filter_upwards [he] with z hz x hx
  exact h.mask_match x (hz x _ (by rwa [sub_add_cancel]))

end Room
end Gauge
end Critical.Shield.Method.Vary
