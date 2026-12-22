import Critical.TangentThirdStencil

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3InterpolationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3InterpolationTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def maskPrice (A B C : ℝ) := C*A^2+2*B*(C*B)

theorem maskPrice_nn (h : 0 ≤ B) (k : 0 ≤ C) : 0 ≤ maskPrice A B C := by
  unfold maskPrice; positivity

theorem interpolate {J : Op} {r : ℝ} {a b : H} (z : Ω)
    (hw : 0 < w) (ht : y.S=w^2) (hc : 0 ≤ C)
    (hr : r = Real.exp (-(κ/2*(R/w))))
    (hq : ‖N‖ ≤ C/r)
    (hp : ∀ u v : H, ‖⟪normalized y u,J v⟫_ℂ -
      ⟪normalized y u,N (normalized y v)⟫_ℂ‖ ≤ C*r*‖u‖*‖v‖)
    (hu : ‖y.field z u‖ ≤ A) (hv : ‖y.field z v‖ ≤ A)
    (hs : ‖liftOp y z u‖ ≤ w^2*B) (hb : ‖b‖ ≤ w^2*B)
    (h₁ : ‖liftOp y z u-a‖ ≤ toll w B κ R)
    (h₂ : ‖liftOp y z v-b‖ ≤ toll w B κ R) :
    ‖slab (angle y J) u v z - ((w^2:ℝ):ℂ)⁻¹*⟪a,N b⟫_ℂ‖ ≤
      toll w (maskPrice A B C) (κ/2) R := by
  have hr' : 0 < r := hr ▸ Real.exp_pos _
  have hn := div_nonneg hc hr'.le
  have ha := angle_test hp u v z
  rw [ht] at ha
  have hm := cut_pair (c:=a) (b:=N (liftOp y z v)) (d:=N b) (C:=C/r*B) hw hs
    (((N.le_of_opNorm_le hq b).trans (mul_le_mul_of_nonneg_left hb hn)).trans_eq (by ring))
    h₁ (by rw [← map_sub];exact ((N.le_of_opNorm_le hq _).trans
      (mul_le_mul_of_nonneg_left h₂ hn)).trans_eq (by unfold toll;ring))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (ha.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hv
        (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans hu)))
      (sq_nonneg _))) hm).trans_eq ?_)
  have he : Real.exp (-(κ*(R/w))) = r^2 := by rw [hr,sq,← Real.exp_add];congr 1;ring
  unfold maskPrice toll
  rw [he,← hr]
  field_simp
  ring

theorem Stencil.interpolation {J : Op}
    (h : Stencil y J w C) (hw : 0 < w) (ht : y.S=w^2) (hk : 0 < κ)
    (hR : 0 < R) (hV : ∀ z, ∀ {x f}, Probe w x f → ‖y.field z f‖ ≤ A) :
    ∃ Q : Op,
    (∀ {x f r}, Inside f x r → Inside (Q f) x (r+2*w)) ∧
    ∀ z {x x' f g}, Probe w x f → Probe w x' g → ‖liftOp y z f‖ ≤ w^2*B →
      ∀ a b, ‖b‖ ≤ w^2*B → ‖liftOp y z f-a‖ ≤ toll w B κ R →
      ‖liftOp y z g-b‖ ≤ toll w B κ R →
      ‖slab (angle y J) f g z - ((w^2:ℝ):ℂ)⁻¹*⟪a,Q b⟫_ℂ‖ ≤
        toll w (maskPrice A B C) (κ/2) R := by
  obtain ⟨Q,hq,hl,hr⟩ := h.pencil (Real.exp (-(κ/2*(R/w)))) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  exact ⟨Q,hl,fun z _ _ _ _ hf hg hs a b hb h₁ h₂ =>
    interpolate z hw ht h.cost rfl hq hr (hV z hf) (hV z hg) hs hb h₁ h₂⟩

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
