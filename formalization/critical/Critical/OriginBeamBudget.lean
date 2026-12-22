import Critical.OriginBeamFourth

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamBudgetTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4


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

theorem beam_growth {s : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 < δ)
    (hs : 1 ≤ s) : beamPrice A (B*s) C δ ≤ beamPrice A B C δ*s^2 := by
  let d := statePrice B δ
  have hn := zero_le_one.trans hs
  have hp : 0 ≤ d := by unfold d statePrice; positivity
  have h₁ : statePrice (B*s) δ ≤ d*s := by unfold d statePrice; rw [mul_div_right_comm];linarith only [hs]
  have h₂ : d*s ≤ d*s^2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hs (by decide)) hp
  have h₃ := mul_le_mul_of_nonneg_left (le_self_pow₀ hs (by decide : (2:ℕ) ≠ 0))
    (by positivity : 0 ≤ 16*B/δ+16*B*C)
  refine (add_le_add (show 16*(B*s)/δ+16*(B*s)*C ≤ _ from
      (le_of_eq (by ring : 16*(B*s)/δ+16*(B*s)*C = (16*B/δ+16*B*C)*s)).trans h₃)
    (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (h₁.trans h₂) ha) (le_refl (32*(B*s)^2*C))) hd.le)).trans_eq ?_
  unfold beamPrice d
  ring

structure Resolution (D κ E A N L : ℝ) : Prop where
  lower : 0 ≤ A
  sample : 0 < N
  limit : 32*D ≤ L
  small : 2*E*E*Real.exp (-(κ/64)*L) ≤ 256*A
  price : 12*(256*A)^2*(row L κ)^3 ≤ (N^(1/100:ℝ)*A/16)^2

theorem resolve (C D : ℝ) (n : ℕ) (hk : 0 < κ) :
    ∀ᶠ S in atTop, ∀ {N A E : ℝ}, 1 ≤ S*A → 1 ≤ N → S ≤ 2*N →
      0 ≤ E → E ≤ C*S^n → Resolution D κ E A N (readRadius S) := by
  filter_upwards [read_distant (2*C^2) D (n*2) hk,read_row_final 256 κ,
    eventually_ge_atTop (1:ℝ)] with S h₁ h₂ hs
  intro N A E ha hn hu he hc
  have hp := zero_lt_one.trans_le hs
  have hh : 1/S ≤ A := (div_le_iff₀' hp).mpr ha
  have ha₀ : 0 ≤ A := (by positivity : 0 ≤ 1/S).trans hh
  have he' : 2*E*E ≤ 2*C^2*S^(n*2) := by
    rw [pow_mul,mul_assoc (2:ℝ) (C^2),← mul_pow,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hc _) (by norm_num)
  obtain ⟨hl,ht⟩ := h₁ (x := 1) (q₀ := 1/S) (B := 1) (by rw [mul_one_div,div_self hp.ne']) le_rfl le_rfl he'
  have ht' := h₂ (A := Real.sqrt A) hn hu
  rw [Real.sq_sqrt ha₀] at ht'
  refine ⟨ha₀,zero_lt_one.trans_le hn,hl,ht.trans ?_,ht'⟩
  rw [one_mul,mul_one]
  have hx : 1/S ≤ 1 := (div_le_one hp).mpr hs
  linarith only [pow_le_of_le_one (by positivity : 0 ≤ 1/S) hx (by decide : (2:ℕ) ≠ 0),hh,ha₀]

theorem Resolution.apply {N : ℝ} (h : Resolution D κ E A N L)
    (k₁ : Beam S₁ w B D κ) (k₂ : Beam S₂ w C D κ)
    (hm : Measurable T₀) (hu : w ≤ 1) (hk : 0 < κ) (hs : SeparateTape P T₀ (D*w))
    (hv : Illuminated (P := P) T₀ S₁ V) (hj : Illuminated (P := P) T₀ S₂ J)
    (hp : V*J ≤ A^2) (hb : B ≤ E) (hc : C ≤ E) :
    let F z := couple w S₁ S₂ unitVector unitVector (T₀ z)
    Integrable F μ ∧ RMS P (centeredRead P F) (N^(1/100:ℝ)*A/16) := by
  have h₁ := h.lower
  have h₂ := h.sample
  exact k₁.total k₂ hm hu hk hs hv hj h₁ hp h.limit
    (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hc k₂.cost
        (mul_nonneg (by norm_num) (k₁.cost.trans hb))) (by positivity)) h.small)
    (by positivity) h.price

end Residual
end Critical.Trajectory.FirstContact.Outer

