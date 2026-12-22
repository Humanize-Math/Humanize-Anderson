import Critical.MeterPosition
import Critical.MeterClamp

/-! A common integrable majorant for the variation of a recorded
matrix and the corresponding input potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Gauge
variable (s : Gauge W φ m B A)
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

theorem start_change :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input} (h : s.Room w) (g : s.Room u),
    ∃ D : (ℕ → Ω) → ℝ, Integrable D μ ∧ (∫ z, D z ∂μ) ≤ C*dist w u ∧
      ∀ z, dist w u ≤ D z ∧ ‖h.source.V (restore W z) - g.source.V (restore W z)‖ ≤ D z := by
  obtain ⟨K,hK,hs⟩ :=
    RollingNoise.field_change φ (Real.exp_pos (-(A+2))) (Seed.copy W 0)
  let a := Real.pi / Real.sqrt (A+2)
  let T := B*Real.exp (2*(A+2))
  have hb := (s.start 0).hb
  have hn := s.pos
  have ha : 0 < a := by unfold a; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  let L := T/a+2*T+1
  have hl : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hl₀ := zero_le_one.trans hl
  refine ⟨L+8*K,by positivity,?_⟩
  intro w u h g
  let X (z : ℕ → Ω) := ‖φ.sample (Seed.copy W 0) h.data.i.ε z -
    φ.sample (Seed.copy W 0) g.data.i.ε z‖
  have hx : Integrable X μ ∧ (∫ z, X z ∂μ) ≤ K * dist h.indexScale g.indexScale :=
    hs h.indexScale g.indexScale
  let D (z : ℕ → Ω) := L * dist w u + 8 * X z
  refine ⟨D,(integrable_const (L*dist w u)).add (hx.1.const_mul 8),?_,?_⟩
  · rw [show D = (fun z => L * dist w u + 8*X z) from rfl,
      integral_add (integrable_const (L*dist w u)) (hx.1.const_mul 8),integral_const,
      Measure.real,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul,add_mul L (8*K),mul_assoc 8 K]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hx.2.trans (mul_le_mul_of_nonneg_left (h.scale_dist g) hK)) (by norm_num))
  intro z
  have hp : 0 ≤ X z := norm_nonneg _
  refine ⟨(le_mul_of_one_le_left dist_nonneg hl).trans (le_add_of_nonneg_right
    (by positivity : 0 ≤ 8*X z)),?_⟩
  have hm := VaryMatrix.initial_motion W φ h.data.kinetic g.data.kinetic h.data.c g.data.c
    hb.le ha (i := h.data.i) (j := g.data.i) h.coupling_min g.coupling_min z hp
    (fun x => by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans
        ((φ.sample (Seed.copy W 0) h.data.i.ε z -
          φ.sample (Seed.copy W 0) g.data.i.ε z).norm_coe_le_norm x))
  have h₁ := mul_le_mul (div_le_div_of_nonneg_right h.maximum ha.le)
    (h.coupling_dist g) (abs_nonneg _) (div_nonneg ht ha.le)
  have h₂ := add_le_add (h.threshold_dist g) (mul_le_mul_of_nonneg_right g.coupling_max hp)
  exact (hm.trans (add_le_add (add_le_add h₁ h₂) (h.mass_dist g))).trans_eq
    (by unfold D L T; rw [add_mul,add_mul,one_mul]; abel)

end Gauge
end Critical.Shield.Method.Vary
