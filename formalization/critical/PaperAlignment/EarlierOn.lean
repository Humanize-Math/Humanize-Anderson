import PaperAlignment.EarlierColumns

/-! Compact response columns tested against the difference on a restricted ball. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body
variable {Ω : Type} [MeasurableSpace Ω] {β C δ S R r L D K : ℝ} {a : Contact (ℕ → Ω) β}
  {z z' : ℕ → Ω} {u x : UnitTorus} {p : PT}

def EarlierOn (x : UnitTorus) (R : ℝ) (T : Op) (L : ℝ) :=
  ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
    ‖T (v:UV)‖ ≤ L*‖(v:UV)‖

variable {T U : Op} {f : UV}

theorem EarlierOn.zero_of_equal
    (h : ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
      T (v:UV) = U (v:UV)) :
    EarlierOn x R (U-T) 0 := by
  intro v hv
  rw [ContinuousLinearMap.sub_apply,h v hv,sub_self,norm_zero,zero_mul]

theorem EarlierOn.plus (h : EarlierOn x R T L) (g : EarlierOn x R U K) :
    EarlierOn x R (T+U) (L+K) := by
  intro v hv
  rw [ContinuousLinearMap.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h v hv) (g v hv))

theorem EarlierOn.scale (h : EarlierOn x R T L) (d : ℝ) :
    EarlierOn x R (d • T) (‖d‖*L) := by
  intro v hv
  rw [ContinuousLinearMap.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v hv) (norm_nonneg _)

theorem EarlierOn.compact (h : EarlierOn x R T L) (hr : 0 < r) (hR : 0 ≤ R)
    (hx : dist x u ≤ R/240) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hf : CompactInput f u r C δ) :
    ‖T f‖ ≤ C*(‖T‖*Real.exp (-(δ*(R/r/10))) + 2*L) := by
  have hc := (norm_nonneg _).trans hf.1
  have hn : 0 ≤ R/r/10 := by positivity
  obtain ⟨v,hv,he⟩ := hf.2 _ hn
  have hh := h v (Room.testing_shift hr hR hx hv)
  have he' : ‖f-(v:UV)‖ ≤ C := he.trans
    (mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hv' : ‖(v:UV)‖ ≤ 2*C := by
    have hu := norm_sub_norm_le (v:UV) f
    rw [norm_sub_rev] at hu
    linarith only [hu,he',hf.1]
  rw [show T f = T (f-(v:UV)) + T (v:UV) by rw [map_sub,sub_add_cancel]]
  exact (norm_add_le _ _).trans ((add_le_add
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
    (hh.trans (mul_le_mul_of_nonneg_left hv' hL))).trans_eq (by ring))

end Critical.Shield.Method.Vary.Gauge.Board