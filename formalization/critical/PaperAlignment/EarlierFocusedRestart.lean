import PaperAlignment.EarlierFocusedIdentity
import PaperAlignment.EarlierSlope

/-! Exact restart at the physical boundary for the frozen reference reading
with all kinetic directions retained. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedRestartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def earlierFocusedNorm (hj : j < s.grid.k) {i : ℕ} (hi : i ≤ s.grid.k)
    {u : ℝ} (hu : u ∈ s.grid.arc i) (z : ℕ → Ω) (f : H) :=
  ((((τ)^2)⁻¹:ℝ):ℂ) • h.earlierFocusedReturn hj hi hu z f

def earlierFocusedOld (hj : j < s.grid.k) {i : ℕ} (hi : i ≤ s.grid.k)
    {u : ℝ} (hu : u ∈ s.grid.arc i) (z : ℕ → Ω) (f : H) (T : Op) :=
  let b := h.contact hi hu
  let v := h.earlierFocusedNorm hj hi hu z f
  (((τ)^3*b.base^2:ℝ):ℂ)*⟪v,T v⟫_ℂ

theorem earlier_focused_restart (hj : j < s.grid.k) {i : ℕ} (hi : i ≤ s.grid.k)
    {u : ℝ} (hu : u ∈ s.grid.arc i) (z : ℕ → Ω) (f : H) (v : Input) (V U : Op) :
    let b := h.contact hi hu
    let T := sandwich b z v.2.1 U
    let g := h.selected hj z f
    h.earlierRow hj z v V f =
      (h.earlierFocusedOld hj hi hu z f T).re - (⟪g,(V-U) g⟫_ℂ).re/(τ) := by
  intro b T g
  let a := h.frozenFace hj
  let f' := Frozen.Reference.adjusted h hj z h.frozen_above f
  have hp := a.principal.trans b.principal.symm
  have hh := congrArg Complex.re (restart a b z hp v.2.1 V U f' f')
  have mul_real (t : ℝ) (z : ℂ) : ((t:ℂ)*z).re = t*z.re := by simp
  have swap (x y : H) : (⟪x,y⟫_ℂ).re = (⟪y,x⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  simp only [mul_real,Complex.sub_re] at hh
  have he : a.G z f' = g := Frozen.Reference.adjusted_green h hj z h.frozen_above f
  rw [he] at hh
  rw [h.earlierRow_eq]
  change a.base^2*(⟪sandwich a z v.2.1 V f',f'⟫_ℂ).re/(τ) = _
  rw [swap,hh]
  unfold earlierFocusedOld earlierFocusedNorm earlierFocusedReturn
  dsimp only
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,mul_real,
    mul_real,mul_real]
  change (b.base^2*(⟪returned a b z f',T (returned a b z f')⟫_ℂ).re -
    (⟪g,(V-U) g⟫_ℂ).re)/(τ) =
    (τ)^3*b.base^2*(((τ)^2)⁻¹*(((τ)^2)⁻¹*(⟪returned a b z f',T (returned a b z f')⟫_ℂ).re)) -
    (⟪g,(V-U) g⟫_ℂ).re/(τ)
  have ht := s.grid.pos (j+1)
  field_simp <;> ring

end Room
end Gauge
end Critical.Shield.Method.Vary