import Critical.TangentThirdFixedColumns
import Critical.TangentThirdBridge

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3PaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3PaidTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Tangent.Cubic (Price weight)
variable {χ : I → I → Ω → ℂ} {K : Op}


open Tangent.Cubic (FiniteSlot)
open Shield.Method.Vary.Gauge.Shot (Paid)

theorem triple_congr (he : X =ᵐ[μ] F) :
    τ₃ μ X Y Z = τ₃ μ F Y Z := by
  have ha {X Y : Ω → ℂ} (h : X =ᵐ[μ] Y) : avg μ X = avg μ Y := integral_congr_ae h
  have hxy : X*Y =ᵐ[μ] F*Y := he.mul (.refl _ _)
  have hxz : X*Z =ᵐ[μ] F*Z := he.mul (.refl _ _)
  have hxyz : X*Y*Z =ᵐ[μ] F*Y*Z := hxy.mul (.refl _ _)
  simp only [Tangent.Cubic.triple,ha he,ha hxy,ha hxz,ha hxyz]

theorem paid_triple (hx : AEStronglyMeasurable X μ) (ha : 0 ≤ A)
    (h : Paid P (fun z => ‖X z‖^2) (A^2)) (hy : Quart P Y B) (hz : Quart P Z C) :
    ‖τ₃ μ X Y Z‖ ≤ 6*A*B*C := by
  let V := hx.mk X
  have he : X =ᵐ[μ] V := hx.ae_eq_mk
  obtain ⟨R,hi,hb,hr⟩ := h
  have hm : Measurable V := hx.stronglyMeasurable_mk.measurable
  have hp : ∀ᵐ z ∂μ, ‖V z‖^2 ≤ R z := by
    filter_upwards [hr,he] with z h₁ h₂
    rw [h₂,abs_of_nonneg (sq_nonneg _)] at h₁
    exact h₁
  have ht : Integrable (fun z => ‖V z‖^2) μ := hi.mono'
    (hm.norm.pow_const _).aestronglyMeasurable
    (by filter_upwards [hp] with z h₁; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h₁)
  have hh : RMS P V A :=
    ⟨hm,ha,fun z => norm_nonneg _,hm.norm,ht,(integral_mono_ae ht hi hp).trans hb⟩
  rw [triple_congr he]
  exact hh.triple_bound hy hz

theorem paid_difference (hx : Integrable X μ) (hf : Integrable F μ) (ha : 0 ≤ A)
    (h : Paid P (fun z => ‖X z-F z‖^2) (A^2))
    (h₁ : FiniteSlot μ Y) (h₂ : FiniteSlot μ Z)
    (hy : Quart P Y B) (hz : Quart P Z C) :
    ‖τ₃ μ X Y Z-τ₃ μ F Y Z‖ ≤ 6*A*B*C := by
  have hev {x y : Ω → ℂ} (hx : Integrable x μ) (hy : Integrable y μ) :
      avg μ (x-y) = avg μ x-avg μ y := integral_sub hx hy
  have he : τ₃ μ X Y Z-τ₃ μ F Y Z = τ₃ μ (X-F) Y Z := by
    unfold Tangent.Cubic.triple
    simp only [sub_mul,hev hx hf,hev (h₁.right hx) (h₁.right hf),
      hev (h₂.right hx) (h₂.right hf),hev (h₂.right (h₁.right hx)) (h₂.right (h₁.right hf))]
    ring
  rw [he]
  exact paid_triple (hx.sub hf).aestronglyMeasurable ha h hy hz

def tollWeight (s : ℝ) (i : I) := 1+s*frequency i

theorem toll_one (hs : 0 < r) (i : I) : 1 ≤ tollWeight r i :=
  le_add_of_nonneg_right (mul_nonneg hs.le (squareSum_nonneg _))

theorem toll_zero (r : ℝ) : tollWeight r 0 = 1 := by
  simp [tollWeight,frequency,squareSum]

variable {ν : I → I → Ω → ℂ}

theorem paid_assembled (hb : ∀ i j, FiniteSlot μ (note U i j))
    (hu : ∀ i j, Quart P (note U i j) B)
    (hx : ∀ i j, Integrable (χ i j) μ) (hf : ∀ i j, Integrable (ν i j) μ)
    (ha : 0 ≤ A) (hs : 0 < r)
    (h : ∀ i j, Paid P (fun z => ‖χ i j z-ν i j z‖^2) ((A*tollWeight r j)^2)) :
    Price r (18*A*B*B/r) (assembled P U χ-assembled P U ν) := by
  have hB := (hu 0 0).lower
  have hslot (i j k l a b : I) :=
    paid_difference (hx i j) (hf i j)
      (mul_nonneg ha (zero_le_one.trans (toll_one hs j))) (h i j)
      (hb k l) (hb a b) (hu k l) (hu a b)
  refine ⟨hs,by positivity,fun k => ?_⟩
  have hh : 6*(A*tollWeight r 0)*B*B ≤ 6*(A*tollWeight r k)*B*B := by
    rw [toll_zero]
    gcongr
    exact toll_one hs _
  rw [Pi.sub_apply,assembled,assembled,add_sub_add_comm,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((hslot 0 0 0 k k 0).trans hh)
      (hslot 0 k 0 0 k 0))) ((hslot k 0 0 0 0 k).trans hh)).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Tangent.Cubic.warm_le hs.le k) (by positivity))
  rw [← mul_assoc _ r,div_mul_cancel₀ _ hs.ne',tollWeight]
  ring


end Residual
end Critical.Trajectory.FirstContact.Outer
