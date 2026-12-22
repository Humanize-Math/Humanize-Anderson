import PaperAlignment.PowerCrudeOutput
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance localMaskDerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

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
local instance localMaskDerMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance localMaskDerBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


open Even.Pieces Alarm.OffBall.Collar

local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j

local notation "ω₀" => Real.sqrt (s.grid.t (j+1))
local notation "cap₀" => m.reach ⌊A⌋₊ ω₀
local notation "cost₀" => m.cost s.grid ⌊A⌋₊ j
variable {z' : ℕ → Ω} {x : UnitTorus} {D' : Operator}


theorem maskRate_local (hj : j < s.grid.k) (v : Input)
    (ha : AgreeOn (h.layer j z) (h.layer j z') x (R + cap₀))
    (hv : ∀ f, Inside f x (R + cap₀) → D f = D' f)
    (t : UnitTorus) (ht : dist t x ≤ R+ω₀)
    (hi : m.input W s.grid ⌊A⌋₊ j (restore W z) t =
      m.input W s.grid ⌊A⌋₊ j (restore W z') t) :
    h.maskRate j z v D t = h.maskRate j z' v D' t := by
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast;linarith only [s.large]))
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hs : m.d.spread hr (h.output j z) t = m.d.spread hr (h.output j z') t := by
    rw [output,output,m.d.spread_eq,m.d.spread_eq]
    apply integral_congr_ae
    filter_upwards with y
    rcases le_or_gt (dist t y) ω₀ with hy|hy
    · have he : (h.node j).F (restore W z) y = (h.node j).F (restore W z') y :=
        m.choice_local s.grid h.symbol hn j (h.stage j) ha y (by
          linarith only [ht,hy,dist_comm t y,dist_triangle y t x])
      rw [he]
    rw [m.d.support hr t y hy,zero_mul,zero_mul]
  have hg : m.d.spread hr (h.outputRate j z v D) t =
      m.d.spread hr (h.outputRate j z' v D') t := by
    change ContinuousMap.evalCLM ℝ t (m.d.spread hr (h.outputRate j z v D)) =
      ContinuousMap.evalCLM ℝ t (m.d.spread hr (h.outputRate j z' v D'))
    rw [Density.spread,Density.spread,
      ← (ContinuousMap.evalCLM ℝ t).integral_comp_comm (h.every_output_integrable hj z v D),
      ← (ContinuousMap.evalCLM ℝ t).integral_comp_comm (h.every_output_integrable hj z' v D')]
    apply integral_congr_ae
    filter_upwards with y
    rcases le_or_gt (dist t y) ω₀ with hy|hy
    · rw [h.outputRate_local hj v ha hv y (by
        linarith only [ht,hy,dist_comm t y,dist_triangle y t x])]
    change h.outputRate j z v D y * m.d.ρ hr (t,y) =
      h.outputRate j z' v D' y * m.d.ρ hr (t,y)
    rw [m.d.support hr t y hy,mul_zero,mul_zero]
  simp only [maskRate,activateRate,ContinuousMap.coe_mk,hi,hs,hg]

end Room
end Gauge
end Critical.Shield.Method.Vary
end
