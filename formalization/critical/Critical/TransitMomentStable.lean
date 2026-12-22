import Critical.TransitMomentRitz
import Critical.AlarmAgreement

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentStableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Shot Shot.Backheat

namespace Room

variable (h : s.Room w) {i : ℕ} {y : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hi : i < j) (z : ℕ → Ω)
local notation "c₀" => h.contact hj.le hy
local notation "d₀" => h.faceContact (hi.trans hj)
local notation "t₀" => Contact.S (h.contact hj.le hy)
local notation "t₁" => s.grid.t (i+1)
local notation "γ" => 10*q.setup.δ
local notation "w₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "w₁₆" => Shot.warm_pos (s.grid.pos (i+1))


def slotStage : Stage h.symbol (h.layer j z) t₀ γ where
  pos := (c₀).positive
  lower := h.arc_gap hj hy z
  symm := (h.stage j).symmetric (restore W z)
  R := (c₀).G z
  eqn := by
    change IsDomainInverse (Local.op (c₀).a ((c₀).b.A z) (c₀).S) ((c₀).G z)
    rw [Local.op,(c₀).corr_eq]
    exact (c₀).inverse z

theorem slot_form {x : UnitTorus} {R t : ℝ} (z' : ℕ → Ω)
    (hh : ∀ a, ∀ b ∈ testing (R + m.cost s.grid ⌊A⌋₊ j) x,
       (m.data W φ h.data.i s.grid j (restore W z) a b).re =
       (m.data W φ h.data.i s.grid j (restore W z') a b).re) :
    FormError (h.layer j z) (h.layer j z') t 0 (testing R x) := by
  let hn := s.rolling_good.2.1.1
  have hn' : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr (by linarith only [s.large] : 1 ≤ A)
  let d := m.startAt h.data.i s.grid B h.data.c h.data.kinetic h.symbol hn j j
  have hg (u) : d.A (m.data W φ h.data.i s.grid j (restore W u)) = h.layer j u :=
    m.same_start W φ h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol hn j j le_rfl (restore W u)
  have he := Alarm.agreement h.data.i m s.grid B h.data.c h.data.kinetic h.symbol hn j hn' j hh
  intro u hu
  rw [← hg z,← hg z',Screen.form,Screen.form,Sample.apply,Sample.apply,he u hu,
    sub_self,abs_zero,mul_zero,zero_mul]

def slotWidth := A^2 * Real.sqrt t₀ + m.cost s.grid ⌊A⌋₊ j

theorem slot_stable {U : ℝ} (hu : 0 ≤ U) (hr : s.SlotRitz h hj hy U)
    (x : UnitTorus) (f : UnitTorusL2)
    (hp : ‖Decay.weight (screeningDistanceWeight x (Real.sqrt t₀) 1) f‖ ≤ Real.exp 5)
    (z' : ℕ → Ω)
    (hh : ∀ a, ∀ b ∈ testing (h.slotWidth hj hy) x,
       (m.data W φ h.data.i s.grid j (restore W z) a b).re =
       (m.data W φ h.data.i s.grid j (restore W z') a b).re) :
    ‖(c₀).G z f - (c₀).G z' f‖ ≤ 3*t₀*U := by
  have hδ : 0 < γ := mul_pos (by norm_num) q.setup.pos
  exact OffBall.Source.Mark.stable (h.slotStage hj hy z) (h.slotStage hj hy z') hδ hu
    le_rfl le_rfl (by rw [zero_mul]; positivity) (hr z x f hp) (hr z' x f hp)
    (h.slot_form z z' hh)

end Room

end Gauge
end Critical.Shield.Method.Vary
