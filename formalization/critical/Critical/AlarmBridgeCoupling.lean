import Critical.AlarmBridgeRate
import Critical.AlarmBridgeFast
import Critical.MeterClamp

/-! The terminal observable is Lipschitz along the interpolated
curve at any fixed mesh. This uses the saturation of the initial
potential and all later moving masks. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeCouplingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link

private theorem floor_g (h : Inside N x) : 1/Real.sqrt N ≤ (record s.pos x).g := by
  rw [(values s.pos x h).2.1,div_le_iff₀ (Real.sqrt_pos.mpr s.pos)]
  exact (by linarith only [Real.two_le_pi] : 1 ≤ Real.pi).trans h.strength.1

theorem terminal_pair (J : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : State, Trajectory.Body.Safe β J N x →
      Trajectory.Body.Safe β J N y → x.1 = y.1 → ∀ {ε : ℝ}, 0 ≤ ε →
      |x.2.1-y.2.1| ≤ ε → |(x.2.1^2)⁻¹-(y.2.1^2)⁻¹| ≤ ε →
      (∀ k l, |G x k l - G y k l| ≤ ε) →
      |terminalValue (s.sample x) P - terminalValue (s.sample y) P| ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := Along.terminal_cost W φ m s.grid (s.start 0).good.2.1.1 s.pos.le
  let a := 1/Real.sqrt N
  have ha : 0 < a := one_div_pos.mpr (Real.sqrt_pos.mpr s.pos)
  let A := max 1 (B/(Real.exp (-N))^2/a)
  have he : 1 ≤ A := le_max_left _ _
  have hp := zero_le_one.trans he
  refine ⟨C*A,mul_nonneg hC hp,?_⟩
  intro x y hx hy hc ε hε hg hq hG
  have hi := values s.pos x hx.toInside
  have hj := values s.pos y hy.toInside
  have hh : ε ≤ A*ε := le_mul_of_one_le_left hε he
  rw [mul_assoc]
  refine h (s.at_body hx) (s.at_body hy) (mul_nonneg hp hε) ?_ ?_ ?_ ?_
  · intro k l
    rw [hi.2.2,hj.2.2]
    exact (hG _ _).trans hh
  · intro z
    let p := record s.pos x
    let v := record s.pos y
    have hu := VaryMatrix.initial_change W φ p.kinetic v.kinetic p.c v.c (s.start 0).hb.le ha
      (i := p.i) (j := v.i) (s.floor_g hx.toInside) (s.floor_g hy.toInside)
      ((record_scale s.pos x).trans (record_scale s.pos y).symm) z
    refine hu.trans ?_
    change B / (record s.pos x).i.ε^2 / a * |(record s.pos x).g - (record s.pos y).g| +
      |(record s.pos x).c - (record s.pos y).c| ≤ A*ε
    rw [record_scale,hi.1,hj.1,hc,sub_self,abs_zero,add_zero,hi.2.1,hj.2.1]
    exact mul_le_mul (le_max_right _ _) hg (abs_nonneg _) hp
  · rw [hi.2.1,inv_le_comm₀ (by
      have hh := ha.trans_le (s.floor_g hx.toInside)
      rw [hi.2.1] at hh
      exact sq_pos_of_pos hh) s.pos,← one_div]
    exact (variance_window hx.strength s.pos).1
  · rw [hi.2.1,hj.2.1]
    exact hq.trans hh

variable {p z : Record.Box} {T D₀ l r : ℝ} {v : Gauge W φ m B (scale j)}

theorem terminal_curve (v : Gauge W φ m B (scale j))
    (h : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (hb : β ≤ 1)
    (hs : ∀ a ∈ Rect l r, Trajectory.Body.Safe β J (scale j) (curve j p z a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc l r,
      |v.terminalTest (curve j p z) t c - v.terminalTest (curve j p z) u c| ≤ C * |t-u| := by
  obtain ⟨K,hK,h₁⟩ := v.terminal_pair J
  obtain ⟨A,hA,h₂⟩ := h.joint_lip w hb
  refine ⟨K*A,mul_nonneg hK hA,?_⟩
  intro t ht u hu c hc
  obtain ⟨hg,hq,hG⟩ := h₂ t ht u hu c
  rw [mul_assoc]
  exact h₁ _ _ (hs (t,c) ⟨ht,hc⟩) (hs (u,c) ⟨hu,hc⟩) rfl
    (mul_nonneg hA (abs_nonneg _)) hg hq hG

end Gauge
end Critical.Shield.Method.Vary

