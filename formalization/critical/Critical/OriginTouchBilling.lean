import Critical.OriginTouchZero

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchBillingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchBillingTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def bill (d : JetSplit φ) (C : ℝ) := 128*(1+d.a+d.b+2*C)

theorem bill_pos (d : JetSplit φ) (hc : 0 ≤ C) : 0 < bill φ d C := by
  have ha := d.positive
  have hb := d.positive'
  unfold bill
  positivity

theorem offset {X Y : Ω → ℂ} (hx : Integrable X μ) (hy : Integrable Y μ) (r : ℝ)
    (u : RMS P (centeredRead P X) A)
    (v : RMS P (centeredRead P Y) B) (hr : |r| ≤ C) :
    RMS P (centeredRead P (fun z => X z - (r:ℂ)*Y z)) (A+C*B) := by
  have he : centeredRead P (fun z => X z - (r:ℂ)*Y z) =
      fun z => centeredRead P X z - (r:ℂ)*centeredRead P Y z := by
    funext z
    rw [centeredRead,integral_sub hx (hy.const_mul _),integral_const_mul,
      centeredRead,centeredRead,mul_sub]
    abel
  rw [he]
  exact u.sub (scaled v hr)

def Items (d : JetSplit φ) (γ c C t α : ℝ) : Prop :=
  ∀ ψ ∈ ({φ,d.up,d.down} : Set UnitTorusMollifier),
  Fee P (Real.sqrt y.S) (t*(α^2)^2/bill φ d C)
    (pricePair φ W i y ψ γ c unitVector unitVector) ∧
  Fee P (Real.sqrt y.S) (t*α^2/bill φ d C)
    (massPair φ W i y γ unitVector unitVector) ∧
  Fee P (Real.sqrt y.S) (t*α/bill φ d C)
    (target φ W i y ψ γ c unitVector unitVector)

theorem Items.price {d : JetSplit φ} {α : ℝ} (h : Items φ W i y d γ c C t α)
    (hc : 0 ≤ C) (ha : |a| ≤ 2*C*α^2) (hb : |b/(2*γ^2)| ≤ 1) :
    Fee P (Real.sqrt y.S) (t*α^4/128)
      (fun z => full φ W i y d γ a b z - derivative φ W i y d γ c a b z) := by
  have hp := Fee.distribute φ d hb
    (F:=fun ψ => pricePair φ W i y ψ γ c unitVector unitVector)
    (h φ (by simp)).1 (h d.up (by simp)).1 (h d.down (by simp)).1
  simp_rw [full_diff]
  refine (hp.less ((h φ (by simp)).2.1.scaled ha)).relax ?_
  have he := bill_pos φ d hc
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_div_iff₀ he (by norm_num)]
  unfold bill
  exact le_of_eq (by ring)

theorem Items.trial {d : JetSplit φ} {α : ℝ} (h : Items φ W i y d γ c C t α)
    (hc : 0 ≤ C) (ha : |a| ≤ 2*C*α^2) (hb : |b/(2*γ^2)| ≤ 1)
    (hg : 0 < γ) (hu : γ ≤ 1) (hα : 0 < α) (hα' : α ≤ 1) (ht : 1024*C ≤ t) :
    (∃ B, RMS P (derivative φ W i y d γ c a b) B) ∧
    RMS P (centeredRead P (derivative φ W i y d γ c a b)) (t*α/64) := by
  have hp := Fee.distribute φ d hb
    (F:=fun ψ => target φ W i y ψ γ c unitVector unitVector)
    (h φ (by simp)).2.2 (h d.up (by simp)).2.2 (h d.down (by simp)).2.2
  obtain ⟨h₁,h₂⟩ := mass_trial_bounds φ W i y hg
  rw [show derivative φ W i y d γ c a b = _ from funext (derivative_eq φ W i y d γ c a b)]
  refine ⟨⟨_,hp.plain.sub (scaled h₁ ha)⟩,
    (offset hp.plain.int h₁.int a hp.centered h₂ ha).weaken ?_⟩
  have he := bill_pos φ d hc
  have ht' : 0 ≤ t := (by positivity : 0 ≤ 1024*C).trans ht
  have h₃ : (1+d.a+d.b)*(t*α/bill φ d C) ≤ t*α/128 := by
    rw [← mul_div_assoc,div_le_div_iff₀ he (by norm_num)]
    unfold bill
    nlinarith only [show 0 ≤ C*t*α by positivity]
  have h₄ : 2*C*α^2*(4*γ) ≤ t*α/128 := by
    calc
      _ = 1024*C*α*(α*γ)/128 := by ring
      _ ≤ t*α*1/128 := by
        gcongr
        exact mul_le_one₀ hα' hg.le hu
      _ = _ := by ring
  linarith only [h₃,h₄]
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

