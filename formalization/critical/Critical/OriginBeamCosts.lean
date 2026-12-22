import Critical.OriginBeamSpot

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamCostsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamCostsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure Priced (P : ProbabilityMeasure Ω) (T : Ω → Tape j)
    (w D κ E A : ℝ) (S : Tape j → Op) : Prop where
  bound : ∃ K, K ≤ E ∧ Beam S w K D κ
  fourth : Illuminated (P := P) T S A

structure Invoice (P : ProbabilityMeasure Ω) (T : Ω → Tape j) (w D κ E A N L : ℝ) : Prop where
  ready : Resolution D κ E A N L
  small : w ≤ 1
  decay : 0 < κ
  measurable : Measurable T
  separate : SeparateTape P T (D*w)

def Charged (P : ProbabilityMeasure Ω) (X : Ω → ℂ) (A : ℝ) :=
  Integrable X (P : Measure Ω) ∧ RMS P (centeredRead P X) A

variable {N S : ℝ}

theorem Invoice.apply (h : Invoice P T₀ w D κ E A N L)
    (hf : Priced P T₀ w D κ E A S₁) (hg : Priced P T₀ w D κ E A S₂) :
    Charged P (fun z => couple w S₁ S₂ unitVector unitVector (T₀ z)) (N^(1/100:ℝ)*A/16) := by
  obtain ⟨_,hb,h₁⟩ := hf.bound
  obtain ⟨_,hc,h₂⟩ := hg.bound
  exact h.ready.apply h₁ h₂ h.measurable h.small h.decay h.separate hf.fourth hg.fourth
    (le_of_eq (sq A).symm) hb hc

theorem Illuminated.weaken {U : Tape j → Op} (h : Illuminated (P := P) T₀ U V) (hb : V ≤ J) :
    Illuminated (P := P) T₀ U J :=
  fun f => (h f).price (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

def beamRate (S : ℝ) := S^(1/4:ℝ)

theorem beam_rate {U B₀ B₁ C : ℝ} (hU : 0 ≤ U) (hB₀ : 0 ≤ B₀)
    (hB₁ : 0 ≤ B₁) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hV : 0 ≤ V)  :
    ∀ᶠ S : ℝ in atTop, ∀ {A M : ℝ}, 1 ≤ S*A → 0 ≤ M → M^2 ≤ S^(1/8:ℝ) →
      let X := beamPrice U (B₀*S) C δ
      let F := liftPrice V J δ
      let h := B₁*M
      X ≤ S^5 ∧ 16*h ≤ S^5 ∧ 3*h*X ≤ S^5 ∧ F*A ≤ beamRate S*A ∧
        V*A ≤ beamRate S*A ∧ h^2*(F*A) ≤ beamRate S*A ∧ 1 ≤ S*(beamRate S*A) := by
  let c := beamPrice U B₀ C δ
  let l := liftPrice V J δ
  have hc : 0 ≤ c := by unfold c beamPrice statePrice; positivity
  have hl : 0 ≤ l := by unfold l liftPrice gapPrice; positivity
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop c,eventually_ge_atTop (16*B₁),
    eventually_ge_atTop (3*B₁*c),ht.eventually (eventually_ge_atTop l),
    ht.eventually (eventually_ge_atTop V),ht.eventually (eventually_ge_atTop (B₁^2*l))]
    with S hs hs' ht₁ ht₂ hr₁ hr₂ hr₃
  intro A M ha hm hm' X F h
  have hpos := zero_lt_one.trans_le hs
  have ha₀ : 0 ≤ A := nonneg_of_mul_nonneg_right (zero_le_one.trans ha) hpos
  have hp := Real.one_le_rpow hs (by norm_num : (0:ℝ) ≤ 1/8)
  have he : beamRate S = S^(1/8:ℝ) * S^(1/8:ℝ) := by
    rw [beamRate,← Real.rpow_add hpos]; norm_num
  have h₀ : S^(1/8:ℝ) ≤ beamRate S := (le_mul_of_one_le_right (zero_le_one.trans hp) hp).trans_eq he.symm
  have hh : M ≤ S := by
    have hh₀ : S^(1/8:ℝ) ≤ S := by
      simpa using Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (1/8:ℝ) ≤ 1)
    nlinarith only [hm'.trans hh₀,hs]
  have hx : X ≤ c*S^2 := beam_growth hU hB₀ hC hδ hs
  have hc' : c*S^2 ≤ S^3 := (mul_le_mul_of_nonneg_right hs' (sq_nonneg _)).trans_eq (by ring)
  refine ⟨(hx.trans hc').trans (pow_le_pow_right₀ hs (by decide)),?_,?_,
    mul_le_mul_of_nonneg_right (hr₁.trans h₀) ha₀,mul_le_mul_of_nonneg_right
      (hr₂.trans h₀) ha₀,?_,?_⟩
  · rw [show 16*h=16*B₁*M by unfold h;ring]
    exact (mul_le_mul ht₁ hh hm hpos.le).trans ((sq S).symm.trans_le (pow_le_pow_right₀ hs (by decide)))
  · refine (mul_le_mul_of_nonneg_left hx (by unfold h; positivity : 0 ≤ 3*h)).trans ?_
    rw [show 3*h*(c*S^2)=3*B₁*c*M*S^2 by unfold h; ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul ht₂ hh hm hpos.le) (sq_nonneg _)).trans
      ((by ring : S*S*S^2=S^4).trans_le (pow_le_pow_right₀ hs (by decide)))
  · rw [he,show h^2*(F*A) = (B₁^2*l*M^2)*A by unfold h F l; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hr₃ hm' (sq_nonneg _) (by positivity)) ha₀
  · exact ha.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ha₀ (hp.trans h₀)) hpos.le)

end Residual
end Critical.Trajectory.FirstContact.Outer

