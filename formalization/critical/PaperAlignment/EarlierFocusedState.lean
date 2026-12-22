import PaperAlignment.EarlierFocusedRestart
import PaperAlignment.EarlierMiddle
import Critical.TangentSlotScaling

/-! Exact formula in the normalization of the evolving insertion amplitudes. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedStateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1450000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2

theorem earlier_focused_scale (hj : j < s.grid.k) (z : ℕ → Ω) (c : ℝ)
    (v : Input) (D : Op) (f : H) :
    h.earlierRow hj z (c • v) (c • D) f = c*h.earlierRow hj z v D f := by
  simp only [earlierRow,Frozen.Reference.insertion,Screen.form,LinearMap.add_apply,
    LinearMap.comp_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.smul_apply,Prod.smul_snd,Prod.smul_fst,kinetic_scale,← smul_add,
    ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
  ring

end Room
open Tangent
open Lifts (MatrixData)
namespace Board
open Tangent.Match
variable {θ M : ℝ} {i : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "ind" => level s N θ
local notation "t₀" => s.grid.t (j+1)
local notation "UV" => UnitTorusL2
variable [StandardBorelSpace Ω] [Nonempty Ω]

def earlierFrozenPrefix (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (j : ℕ) :=
  ∑ l ∈ Finset.Ico (ind i) j, s.update l (d.inserted hi X z l)

theorem earlier_focused_state (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω)
    (hj : j < s.grid.k) {k : ℕ} (hl : ind i ≤ j) (hu : j ≤ k)
    (hf : (h₀).Follows z (passing w A (r₀) X) (d.state hi X z) (ind i) k)
    (he : d.force hi hi X z = -(scaling w A (r₀) X) • d.state hi X z (ind i))
    (f : UV) :
    let a := s.scheduled d.fit d.small hi
    let V := passing w A (r₀) X
    let σ := scaling w A (r₀) X
    let g := (h₀).selected hj z f
    let T := d.current hi hi X z
    (h₀).earlierRow hj z V (d.state hi X z j) f =
      -((h₀).earlierFocusedOld hj a.bound a.arc z f T).re/σ -
      (⟪g,d.earlierFrozenPrefix hi X z j g⟫_ℂ).re/(t₀) := by
  intro a V σ g T
  have hc : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hw : (-σ) • V = forward (r₀) w.2.1.2.1 X := by
    unfold V passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc.ne',one_smul]
  have hs : d.state hi X z j - d.state hi X z (ind i) = d.earlierFrozenPrefix hi X z j :=
    (h₀).charges z V _ hf hl hu
  have hT := d.current_eq hi hi X z
  rw [←hw] at hT
  change T = Shot.sandwich ((h₀).contact a.bound a.arc) z ((-σ) • V).2.1 (d.force hi hi X z) at hT
  change d.force hi hi X z = (-σ) • d.state hi X z (ind i) at he
  have hh := (h₀).earlier_focused_restart hj a.bound a.arc z f ((-σ) • V)
    ((-σ) • d.state hi X z j) (d.force hi hi X z)
  dsimp only at hh
  rw [←hT,(h₀).earlier_focused_scale,he,←smul_sub,hs,ContinuousLinearMap.smul_apply,
    ←Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul] at hh
  change -σ*((h₀).earlierRow hj z V (d.state hi X z j) f) =
    ((h₀).earlierFocusedOld hj a.bound a.arc z f T).re -
    (-σ*(⟪g,d.earlierFrozenPrefix hi X z j g⟫_ℂ).re)/(t₀) at hh
  apply mul_left_cancel₀ (neg_ne_zero.mpr hc.ne')
  rw [hh,mul_sub]
  field_simp <;> ring

end Board
end Gauge
end Critical.Shield.Method.Vary