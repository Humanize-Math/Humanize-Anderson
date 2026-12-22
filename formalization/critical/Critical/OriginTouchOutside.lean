import Critical.OriginTouchBilling

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchOutsideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchOutsideTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Shield.RollingNoise.Six

theorem scalar_outside (ha : 1 ≤ A) (hs : Real.exp (-(4*A)) ≤ s) :
    (4*(A*(A^2)^2/s))*(A^6*Real.exp (-(25*A))+A^6*Real.exp (-(25*A))) ≤ Real.exp (-A) := by
  have ha₀ := zero_lt_one.trans_le ha
  have hs₀ := (Real.exp_pos _).trans_le hs
  have hv : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hw : 8 ≤ Real.exp (4*A) := by
    have hh : 2 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,ha]
    rw [show (4:ℝ)*A = (4:ℕ)*A by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (8:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hh _)
  calc
    _ = 8*A^11*Real.exp (-(25*A))/s := by ring
    _ ≤ Real.exp (4*A)*(Real.exp A)^11*Real.exp (-(25*A))/Real.exp (-(4*A)) := by gcongr
    _ ≤ Real.exp (-A) := by
      rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by norm_num;linarith)

theorem scalar_core {r L₀ : ℝ} (ha : 1 ≤ A) (hd : |r| ≤ A)
    (hu : H) (hv : ‖hu‖ ≤ A^2) (M : Op) (hl : y.S*‖M‖ ≤ L₀) :
    ‖(r:ℂ)*⟪hu,M hu⟫_ℂ‖ ≤ (A*(A^2)^2/y.S)*L₀ := by
  have hp := y.positive
  have hm := (le_div_iff₀' hp).mpr hl
  have ha₀ := zero_lt_one.trans_le ha
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |r| *(‖hu‖*(‖M‖*‖hu‖)) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _))) (abs_nonneg _)
    _ ≤ A*(A^2*(L₀/y.S*A^2)) := by
      have hh := (norm_nonneg _).trans hm
      gcongr
    _ = _ := by ring

theorem outside {d : JetSplit φ} {E : Set Ω} {Λ' : Ω → ℝ}
    (h : Bulk P Λ A) (k : Bulk P Λ' A)
    (hu : ∀ z, y.S*‖freeNoise φ W i γ z‖ ≤ Λ z)
    (hv : ∀ z, y.S*‖freeNoise d.up W i γ z‖ ≤ Λ z)
    (hw : ∀ z, y.S*‖freeNoise d.down W i γ z‖ ≤ Λ' z)
    (hs : Real.exp (-(4*A)) ≤ y.S)
    (hY : ∀ z, ‖state y z unitVector‖ ≤ A^2)
    (h₁ : d.a ≤ A) (h₂ : d.b ≤ A) (ha : |a| ≤ 1) (hb : |b/(2*γ^2)| ≤ 1)
    (hm : Measurable (full φ W i y d γ a b)) (he : MeasurableSet E)
    (hE : (μ).real E ≤ Real.exp (-(100*A))) :
    RMS P (E.indicator (full φ W i y d γ a b)) (Real.exp (-A)) := by
  have hA := h.pos
  have hs₀ := y.positive
  let D := A*(A^2)^2/y.S
  have hD : 0 ≤ D := by unfold D;positivity
  have hr : (μ).real E ≤ Real.exp (-(25*A))^4 := by
    refine hE.trans_eq ?_
    rw [← Real.exp_nat_mul];congr 1;ring
  have hc := (h.rare he (Real.exp_pos _).le hr).add (k.rare he (Real.exp_pos _).le hr)
  refine second_of (hc.scale (by positivity : 0 ≤ 4*D)) (hm.indicator he)
    (t:=1) (fun z => ?_) zero_lt_one (by rw [one_mul];exact scalar_outside hA hs)
  rw [one_mul]
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,Set.indicator_of_mem hz]
    let L := Λ z^3 + Λ' z^3
    have hL : Λ z ≤ L := (le_self_pow₀ (h.one z) (by decide : 3 ≠ 0)).trans
      (le_add_of_nonneg_right (pow_nonneg (k.nonneg z) _))
    have hL' : Λ' z ≤ L := (le_self_pow₀ (k.one z) (by decide : 3 ≠ 0)).trans
      (le_add_of_nonneg_left (pow_nonneg (h.nonneg z) _))
    have h₃ := scalar_core y hA (hb.trans hA) _ (hY z) _ ((hu z).trans hL)
    have h₄ := scalar_core y hA ((abs_of_pos d.positive).le.trans h₁) _ (hY z) _ ((hv z).trans hL)
    have h₅ := scalar_core y hA ((abs_of_pos d.positive').le.trans h₂) _ (hY z) _ ((hw z).trans hL')
    have h₆ : ‖(a:ℂ)*massFull y z‖ ≤ D*L := by
      have hj := (h.one z).trans hL
      rw [massFull,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_inv,
        Complex.norm_real,Real.norm_of_nonneg hs₀.le]
      have ht := norm_inner_le_norm (𝕜:=ℂ) (state y z unitVector) (state y z unitVector)
      refine le_trans (b := A*(y.S⁻¹*(A^2*A^2))) ?_ ?_
      · have hh := ha.trans hA
        exact mul_le_mul hh (mul_le_mul_of_nonneg_left
          (ht.trans (mul_self_le_mul_self (norm_nonneg _) (hY z))) (by positivity)) (by positivity) (by positivity)
      · exact le_trans (le_of_eq (show _ = D by unfold D;ring)) (le_mul_of_one_le_right hD hj)
    rw [full,dispatch]
    refine (norm_sub_le _ _).trans ((add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h₃ h₄)) h₅)) h₆).trans_eq ?_)
    change D*L+D*L+D*L+D*L = 4*D*L
    ring
  simp [hz]
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

