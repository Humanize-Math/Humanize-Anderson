import Critical.TangentSlotSilence
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotLongZeroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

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

variable (h : s.Room w)
open Even.Pieces Alarm.OffBall.Collar

local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j
local notation "localCost" => m.cost s.grid (⌊A⌋₊:ℝ) j


variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance slotLongZeroSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotLongZeroBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem frozen_zero_on (π : ℕ → H →L[ℝ] RealTorusL2)
    (hj : j ≤ s.grid.k) (hn : 1 ≤ (⌊A⌋₊:ℝ)) :
    ∀ᵐ z ∂ν₀, h.frozenGood j z → ∀ (d : H) (x : UnitTorus) (R : ℝ),
      (∀ k ≤ j, ∀ y, dist y x ≤ R + localCost → h.bareSpot π k d y = 0) →
      ∀ f : UnitTorusL2, Inside f x R → h.frozenNoise π j z d f = 0 := by
  induction j with
  | zero =>
    filter_upwards [h.telescope_noise π hj] with z hz
    intro hs d x R hu f hf
    have hu' : ∀ y, dist y x ≤ R → h.bareSpot π 0 d y = 0 := by
      simpa [Method.cost] using hu 0 le_rfl
    rw [hz hs d 0 le_rfl,Finset.range_zero,Finset.sum_empty,add_zero]
    let V := extendField (h.seedSheet π d)
    change torusMultiplication V f = 0
    apply Lp.ext
    filter_upwards [hf,torusMultiplication_coe V f,Lp.coeFn_zero ℂ 2
      (volume : Measure UnitTorus)] with y hy he hz
    rw [he,hz]
    by_cases hr : dist y x ≤ R
    · have h₀ : V y = 0 := by
        change (((-w.2.1.2.1) • h.bareSpot π 0 d y:ℝ):ℂ) = 0
        rw [hu' y hr,smul_zero,Complex.ofReal_zero]
      rw [h₀,zero_mul]
      rfl
    · rw [hy hr,mul_zero]
      rfl
  | succ j ih =>
    have hj₀ := (Nat.le_succ j).trans hj
    filter_upwards [ih hj₀,h.incidence_step π hj] with z hz ht
    intro hs d x R hu f hf
    have hv := hz ⟨hs.1,fun k hk => hs.2 k (Nat.lt_succ_of_lt hk)⟩
      d x (R + m.reach ⌊A⌋₊ (Real.sqrt (s.grid.t (j+1)))) (by
        intro k hk y hy
        apply hu k (Nat.le_succ_of_le hk) y
        rw [m.cost_step,add_comm (m.cost _ _ _),← add_assoc]
        exact hy)
    have hm : Muted (h.frozenNoise π j z d) x
        (R + m.reach ⌊A⌋₊ (Real.sqrt (s.grid.t (j+1)))) := by
      intro g hg
      rw [hv g hg, inner_zero_left]
    rw [ht (hs.2 j (Nat.lt_succ_self j)) d,ContinuousLinearMap.add_apply,
      hv f (hf.mono (le_add_of_nonneg_right ((Real.sqrt_nonneg _).trans
        (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (j+1))))))),zero_add]
    refine (insert_support s j _ hf).2 ?_
    intro y hy
    have hy' : dist y x ≤ R + Real.sqrt (s.grid.t (j+1)) := hy
    have he : h.bareSpot π (j+1) d y = 0 := by
      apply hu _ le_rfl
      have hc : 0 ≤ m.cost s.grid ⌊A⌋₊ j :=
        Finset.sum_nonneg fun i _ =>
          (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (i+1))))
      rw [m.cost_step]
      exact hy'.trans (add_le_add_left ((m.reach_large hn
        (Real.sqrt_pos.mpr (s.grid.pos (j+1)))).trans (le_add_of_nonneg_left hc)) R)
    have he' := h.jitter_direction (j:=j) (π:=π) (z:=z) (d:=d) y
    rw [he,abs_zero,mul_zero] at he'
    rw [incidence,ContinuousMap.add_apply,h.muted_rate hj z hn hm hy',
      abs_nonpos_iff.mp he',zero_add]

end Room
end Gauge
end Critical.Shield.Method.Vary

