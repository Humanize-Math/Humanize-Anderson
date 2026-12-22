import Critical.TangentThirdPayment

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3DeviationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3DeviationTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Alarm Shield.Alarm.Mass
open Shield.Method.Vary.Gauge.Shot (Scale)
open Tangent.Origin (root hundred grows)
open scoped ENNReal
variable {x x' : UnitTorus} {R κ τ ε g : ℝ} {Λ : Ω → ℝ}

namespace ThirdLocal
variable {q d s b : ℝ} {a r ξ η l k : Op} {u v : H}

open Shield.Method.Vary.Gauge.Shot (liftOp)
open Born
variable {δ γ c : ℝ} (y : Contact Ω δ)
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "bare₀" => fun z => ((y.S:ℂ) • y.bare z : Op)
local notation "ξ₀" => source φ W i y.S γ
local notation "η₀" => source ψ W i y.S γ
local notation "K₀" => y.a.shortGreen y.s
local notation "F₀" => freeNoise φ W i γ
local notation "T₀" => freeNoise ψ W i γ

open Touch Shield.Method Shield.Method.Paths Start
variable {j : ℕ} {S : Ω → Tape (j+1)} {π π' : Tape (j+1) → Tape j}
  {p : Seed.Cover w} {y φ ψ W i} {U V Q : Ω → Op}

variable (h : ThirdSite P S Λ y t w D L κ R c)
  (hf : Ordinary φ W i S Λ π y.S γ w t R) (hg : Ordinary ψ W i S Λ π' y.S γ w t R)
  (hh : Clean φ W i y γ c w t R)
local notation "small₀" => t^(-44:ℤ)
local notation "cost₀" => t^(1024:ℤ)

open Tangent.Cubic (Price)
variable {χ : PAM4D.Grid 4 → PAM4D.Grid 4 → Ω → ℂ}
def deviation (P : ProbabilityMeasure Ω) (T : Ω → Op) (y : Contact Ω δ)
    (F Q : Ω → Op) :=
  assembled P y.field (note T) - WickLeading P (y.a.shortGreen y.s) F Q

theorem difference {K : Op} {V₀ : Ω → Shield.Method.Tape j}
    (h : Network P V₀ p L κ) (hv : Wipe P V₀ p U V K A L κ)
    (ht : Leads P V₀ p χ V Q K A L κ) (ho : Odd P V Q) :
    Price (w^2) (18*tree L κ*A^5) (assembled P U χ - WickLeading P K V Q) := by
  have ha := (ht 0 0).2.full.positive
  have hc := tree_nonneg L κ
  refine ⟨sq_pos_of_pos h.pos,by positivity,fun k => ?_⟩
  have hslot := h.slot hv ht ho
  have add {a b c d : ℂ} {M N : ℝ} (ha : ‖a-b‖ ≤ M) (hb : ‖c-d‖ ≤ N) :
      ‖a+c-(b+d)‖ ≤ M+N := by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  have hh : ‖assembled P U χ k-WickLeading P K V Q k‖ ≤
      18*tree L κ*A^5*w^2 := by
    exact (add (add (hslot 0 0 0 k k 0) (hslot 0 k 0 0 k 0)) (hslot k 0 0 0 0 k)).trans_eq (by ring)
  have he : w^2 ≤ Tangent.Cubic.weight (w^2) k :=
    Tangent.Cubic.warm_small (sq_nonneg _) k

  exact hh.trans (mul_le_mul_of_nonneg_left he (by positivity))

include h hf hg hh in
theorem ThirdSite.deviation (ha : minimum (1/δ) ≤ t) (hγ : 0 < γ) :
    Price y.S (18*tree L κ*(t^(-42:ℤ))^5)
      (deviation P (switched y ψ W i γ) y F₀ T₀) := by
  obtain ⟨p⟩ := Seed.cover h.setup.arrange.lower
  have ho : Odd P F₀ T₀ := fun a b v e r l =>
    linear_three ((free_tones ψ W i hγ).plain a b)
      ((free_tones φ W i hγ).plain v e) ((free_tones φ W i hγ).plain r l)
  have he := difference (h.setup.arrange.network p) (h.wiped hf hh ha p)
    (h.led hf hg hh ha p) ho
  rw [h.setup.time]
  exact he

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
