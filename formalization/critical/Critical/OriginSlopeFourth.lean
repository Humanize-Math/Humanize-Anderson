import Critical.OriginSlopeBeam

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamSlopeFourthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamSlopeFourthTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

namespace Slope
open TwoLoop.Return.Difference
variable {Q : KineticMatrix} {h : ℝ} (l : Fin 4)

def weight (V J B δ : ℝ) :=
  8*(2*(V+gapPrice V J) + B^2*(δ⁻¹)^2*gapPrice V J)

variable {φ W i y}

theorem fourth (hq : matrixCube Q (1/8)) (hc : Controlled φ W i y γ c A V J)
    (hb : 0 ≤ B) (h : ∀ z, y.S*‖y.b.V z‖ ≤ B) (f : H) :
    Fourth P (fun z => vector y l Q hq z f) (weight V J B δ*A*‖f‖^2) := by
  let F (z : Ω) : H := (y.S:ℂ) • y.field z f
  let Y (z : Ω) : H := source φ W i y.S γ z f + gap φ W i y γ f z
  have hm : Measurable F := (y.field_meas f).const_smul (y.S:ℂ)
  have hc' : Continuous (fun u : H => (y.S:ℂ) • u) := continuous_const.smul continuous_id
  have hn : Measurable Y := (hc'.measurable.comp (free_meas φ W i γ f)).add
    (gap_meas φ W i y γ f)
  have hu := (hc.raw.test f).combine (hc.defect f) hn (fun z => norm_add_le _ _)
  have hz (z) : F z-Y z = (y.S:ℂ) • y.bare z (liftOp y z f-wave φ W i y γ f z) := by
    unfold F Y
    rw [source,gap,ContinuousLinearMap.smul_apply,field_action,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
      Born.defect,Born.trial,wave,map_add,map_sub,smul_add,smul_sub,smul_add,smul_sub]
    abel
  have hv := (hc.rest f).image (hm.sub hn) hb (fun z => by
    rw [hz,norm_smul,Complex.norm_real,Real.norm_of_nonneg y.positive.le]
    refine (mul_le_mul_of_nonneg_left ((y.bare z).le_opNorm _) y.positive.le).trans ?_
    rw [← mul_assoc,Contact.bare,norm_neg]
    exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _))
  have hr := hu.combine hv hm (fun z => by
    simpa only [add_sub_cancel] using norm_add_le (Y z) (F z-Y z))
  refine (hr.image (measured y l hq f) (by norm_num : (0:ℝ) ≤ 2) (fun z => ?_)).price ?_
  · unfold F
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg y.positive.le]
    exact vector_bound y l hq z f
  have hc₀ := hc.cost
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hc.pos hc.small (by decide : (2:ℕ) ≠ 0))
    (by unfold gapPrice;positivity : 0 ≤ gapPrice V J*‖f‖^2)
  have hp' := mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ B^2*(δ⁻¹)^2)
  unfold weight
  linarith only [hp,hp']


theorem scale_rate {U B₀ C : ℝ} (hU : 0 ≤ U) (hB₀ : 0 ≤ B₀)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hV : 0 ≤ V) :
    ∀ᶠ S : ℝ in atTop, ∀ {A M : ℝ}, 1 ≤ S*A → 0 ≤ M → M^2 ≤ S^(1/8:ℝ) →
      let X := beamPrice U (B₀*S) C δ
      2*price (B₀*S) δ ≤ S^3 ∧ budget (B₀*S) δ X ≤ S^5 ∧
        weight V J (B₀*M) δ*A ≤ beamRate S*A ∧ 1 ≤ S*(beamRate S*A) := by
  let c := beamPrice U B₀ C δ
  let l := weight V J B₀ δ
  have hc : 0 ≤ c := by unfold c beamPrice statePrice; positivity
  have hl : 0 ≤ l := by unfold l weight gapPrice; positivity
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (budget B₀ δ c),
    ht.eventually (eventually_ge_atTop l)] with S hs hs' ht'
  intro A M ha hm hm' X
  have hpos := zero_lt_one.trans_le hs
  have ha₀ : 0 ≤ A := nonneg_of_mul_nonneg_right (zero_le_one.trans ha) hpos
  have hp := Real.one_le_rpow hs (by norm_num : (0:ℝ) ≤ 1/8)
  have he : beamRate S = S^(1/8:ℝ) * S^(1/8:ℝ) := by
    rw [beamRate,← Real.rpow_add hpos]; norm_num
  have h₀ : S^(1/8:ℝ) ≤ beamRate S := (le_mul_of_one_le_right (zero_le_one.trans hp) hp).trans_eq he.symm
  have hx : X ≤ c*S^2 := beam_growth hU hB₀ hC hδ hs
  have hr : price (B₀*S) δ ≤ price B₀ δ*S^2 := by
    unfold price
    rw [add_mul,mul_pow,div_mul_eq_mul_div]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_self_pow₀ hs (by decide)) hB₀) le_rfl
  have hl' : budget B₀ δ c*S^2 ≤ S^3 :=
    (mul_le_mul_of_nonneg_right hs' (sq_nonneg _)).trans_eq (by ring)
  have hv : weight V J (B₀*M) δ ≤ l * S^(1/8:ℝ) := by
    have hg : 0 ≤ gapPrice V J := by unfold gapPrice;positivity
    have hn := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*(V+gapPrice V J))
    have hj := mul_le_mul_of_nonneg_left hm'
      (by positivity : 0 ≤ B₀^2*(δ⁻¹)^2*gapPrice V J)
    unfold l weight
    linarith only [hn,hj]
  have hh : 0 ≤ price (B₀*S) δ := by unfold price;positivity
  refine ⟨le_trans ?_ hl',le_trans ?_ (hl'.trans (pow_le_pow_right₀ hs (by decide))),
    mul_le_mul_of_nonneg_right (hv.trans ?_) ha₀,?_⟩
  · unfold budget
    linarith only [hh,hr,mul_nonneg hc (sq_nonneg S)]
  · unfold budget
    linarith only [hx,hr]
  · exact (mul_le_mul_of_nonneg_right ht' (zero_le_one.trans hp)).trans_eq he.symm
  · exact ha.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ha₀ (hp.trans h₀)) hpos.le)

end Slope

end Residual
end Critical.Trajectory.FirstContact.Outer

