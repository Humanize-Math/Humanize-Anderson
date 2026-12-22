import Critical.TangentThirdMerge
import Critical.TangentThirdAssemble

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3StableFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3StableTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

open Touch
open Shield.Method.Vary.Gauge.Shot (Scale)
namespace ThirdLocal
variable {Λ : Ω → ℝ} {a b d m n : ℤ}


def Stable (P : ProbabilityMeasure Ω) (T : Ω → Tape j) (U : Ω → Op)
    (t w D κ : ℝ) (m : ℤ) := ∃ E, Scale t m E ∧ Local P T (slab U) w E D κ

theorem Stable.add (h : Stable P S U t w D κ m) (k : Stable P S V t w D κ n)
    (h₁ : m < a) (h₂ : n < a) : Stable P S (U+V) t w D κ a := by
  obtain ⟨_,he,hu⟩ := h
  obtain ⟨_,hf,hv⟩ := k
  exact ⟨_,he.add hf h₁ h₂,hu.combine hv (fun f g z => by
    simp only [slab,Pi.add_apply,ContinuousLinearMap.add_apply,inner_add_right])⟩

theorem Stable.surface (h : Stable P S U t w D κ 900)
    (hc : 256 ≤ t) (hm : ∀ f g, Measurable (slab U f g))
    (hb : ∀ z, w^2*‖U z‖ ≤ t^(79:ℤ)*Λ z^2) :
    Surface P S Λ U t w D κ 80 900 := by
  refine ⟨hm,?_,h⟩
  intro x y f g hf hg z
  have ht : 0 < t := by linarith
  refine (small_inner hf.size (((U z).le_opNorm g).trans
    (mul_le_mul_of_nonneg_left hg.size (norm_nonneg _)))).trans ?_
  calc
    _ = w^2*256*(w^2*‖U z‖) := by ring
    _ ≤ w^2*t*(t^(79:ℤ)*Λ z^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc (sq_nonneg _)) (hb z)
        (by positivity) (by positivity)
    _ = _ := by
      rw [show t^(80:ℤ)=t*t^(79:ℤ) by rw [show (80:ℤ)=1+79 by decide,zpow_add₀ ht.ne',zpow_one]];ring

theorem stable_of_ports {L₁ L₂ : Ω → ℝ} {M₁ M₂ : Tape j → Op}
    (h : Port S L₁ M₁ w B D κ) (k : Port S L₂ M₂ w C D κ)
    (hl₁ : ∀ z, 0 ≤ L₁ z) (hl₂ : ∀ z, 0 ≤ L₂ z) (hel : ∀ z, L₁ z*L₂ z = Λ z^3)
    (hl : Bulk P Λ (t^(4:ℤ))) (hn : 0 < κ) (hm : Measurable S)
    (ht : 4 ≤ t) (hb : Scale t 400 B) (hc : Scale t 400 C)
    (hh : ∀ f g z, slab U f g z = couple w M₁ M₂ f g (S z)) :
    Stable P S U t w D κ 899 := by
  have h₀ : Scale t 24 ((t^(4:ℤ))^6) := by
    rw [← zpow_natCast (t^(4:ℤ)),← zpow_mul]
    exact pure_rate hb.big
  have hr := ((hb.times 4 (by norm_num) ht).mul hc).mul h₀
  exact ⟨_,hr.widen (by decide),(h.price k hl₁ hl₂ hel hl hn hm).same hh⟩

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
