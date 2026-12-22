import Critical.TangentFlowScale
import Critical.OriginMassReal
import Critical.TangentFourthEven


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowStencilFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Return.Difference.Fourth
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

/-! Finite-difference tests for a symbol carrying one marked entry.
The modes are left unsymmetrized until after summation. -/

structure Stencil (s D : ℝ) (f : F) : Prop where
  positive : 0 ≤ D
  value : s * |f 0| ≤ D
  second : ∀ k : I, frequency k ≤ 128 → |2*f 0 - f k - f (-k)| ≤ D
  fourth : Control f (s*D)

namespace Stencil

theorem variation (h : Stencil s D f) :
    Variation (even f) s s (20480*D) := by
  have hd := h.positive
  have hD : D ≤ 20480*D := by linarith
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [even_zero]
    exact h.value.trans hD
  · rw [even_project]
    exact (Shield.Method.Vary.Gauge.project_small h.second).trans hD
  rw [show s*(20480*D) = 20480*(s*D) by ring]
  exact h.fourth.even

theorem add (h : Stencil s A f) (p : Stencil s B g) (hs : 0 ≤ s) :
    Stencil s (A+B) (f+g) := by
  refine ⟨add_nonneg h.positive p.positive,?_,?_,?_⟩
  · rw [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hs).trans
      ((mul_add _ _ _).le.trans (add_le_add h.value p.value))
  · intro k hk
    simp only [Pi.add_apply]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
      (add_le_add (h.second k hk) (p.second k hk)))
    congr 1
    ring
  intro ds hd k
  change |iter ds (fun x => f x + g x) k| ≤ _
  rw [iter_add]
  exact (abs_add_le _ _).trans ((add_le_add (h.fourth ds hd k)
    (p.fourth ds hd k)).trans_eq (by ring))

theorem scale (h : Stencil s A f) (hc : 0 ≤ C) :
    Stencil s (C*A) (fun k => C*f k) := by
  refine ⟨mul_nonneg hc h.positive,?_,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg hc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.value hc
  · intro k hk
    rw [show 2*(C*f 0)-C*f k-C*f (-k) = C*(2*f 0-f k-f (-k)) by ring,
      abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (h.second k hk) hc
  intro ds hd k
  rw [iter_scale,abs_mul,abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (h.fourth ds hd k) hc).trans_eq (by ring)

theorem weaken (h : Stencil s A f) (hs : 0 ≤ s) (ha : A ≤ B) :
    Stencil s B f := by
  refine ⟨h.positive.trans ha,h.value.trans ha,
    fun k hk => (h.second k hk).trans ha,fun ds hd k => ?_⟩
  exact (h.fourth ds hd k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha hs) (tariff_nonneg ds))

end Stencil

end Critical.Tangent.Cubic
