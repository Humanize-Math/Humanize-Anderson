import Critical.TangentFourthMode
import Critical.TangentFourthGauge

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthLeadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

variable {m : UnitTorusMollifier} {g w N θ L : ℝ}

theorem amplitude_neg (m : UnitTorusMollifier) (ε : ℝ) (k : I) :
    amplitude m ε (-k) = amplitude m ε k := by
  unfold amplitude transform
  rw [← integral_neg_eq_self (twisted m (ε • periodicFrequency 1 k)) volume]
  apply integral_congr_ae
  filter_upwards with x
  simp [twisted,m.even,spatialCharacter,periodicFrequency,gridPoint]

theorem jet_neg (m : UnitTorusMollifier) (ε g w : ℝ) (k : I) :
    covarianceJet m ε g w (-k) = covarianceJet m ε g w k := by
  obtain ⟨u,v,c,_,hs⟩ := signed m
  have he (l : I) := congrFun (formula hs ε g w 0) l
  simp only [shift,add_zero,tensor] at he
  rw [he,he,amplitude_neg,amplitude_neg,amplitude_neg]

theorem mode_even (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) (g w : ℝ) (x : I) :
    mode m ε τ Q g w (-x) = mode m ε τ Q g w x := by
  unfold mode
  rw [← (Equiv.neg I).tsum_eq (fun k : I => cutoffGreenSymbol τ
    (matrixSymbol Q (k + -x)) * covarianceJet m ε g w k)]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply,jet_neg,← neg_add,matrixSymbol,matrixForm,periodicFrequency,
    gridPoint,Pi.neg_apply,Int.cast_neg,mul_neg,neg_mul,neg_neg]

open Tangent.Radii Tangent.Origin

theorem leading (m : UnitTorusMollifier) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N in atTop, ∀ {A θ L g w : ℝ} {Q : KineticMatrix},
    Fit N A θ → A ≤ L → L ≤ A+1 → 0 < g → g^2*N ≤ 64 →
    matrixCube Q (2/Real.sqrt N) → |w| ≤ (2+C)*(g^2)^2 →
    let ε := Real.exp (-L)
    let τ := (ε*stretch N A θ L)^2
    Estimate (mode m ε τ Q g w) (τ * (B*g^2*N^(-1/50:ℝ))) := by
  obtain ⟨M,hM,hu⟩ := mode_fourth m
  refine ⟨81920*M*(3+C),by positivity,?_⟩
  filter_upwards [eventual_modes m,grows.eventually (eventually_ge_atTop (16:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1)),eventually_ge_atTop (4096:ℝ)]
    with N hv h₁ h₂ hN
  intro A θ L g w Q p hl ht hg hq hQ hw ε τ
  let ℓ := stretch N A θ L
  have hn := zero_lt_one.trans p.positive
  have hL := p.low.trans hl
  have hp := Real.exp_pos (-L)
  have he : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn.le.trans hL))
  have hs : Tangent.Origin.Small (root N) g ℓ := small p hl ht h₁ h₂ hg hq
  have hr := zero_lt_one.trans_le hs.lower
  have hm : ModesAt m ε τ Q g w := hv hL (sq_pos_of_pos (mul_pos hp hr)) hQ
  have hx : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hN])
  have hy : 2/Real.sqrt N ≤ 1/8 :=
    (div_le_iff₀ (by linarith only [hx])).mpr (by linarith only [hx])
  have hh : matrixCube Q (1/8) := fun i j => (hQ i j).trans hy
  have hτ : 0 < τ := sq_pos_of_pos (mul_pos hp hr)
  have hc : Control (mode m ε τ Q g w) (M*(g^2+|w|) * ε^2) := hu hp he hτ hh hm
  have hd := hc.estimate (mode_even m ε τ Q g w)
  refine ⟨by positivity,fun k => (hd.test k).trans (mul_le_mul_of_nonneg_right ?_
    (sq_nonneg _))⟩
  have hg' : g^2 ≤ 1 := by
    simpa using hs.shrink (by decide : 0+0 ≤ 30)
  have hj : g^2+|w| ≤ (3+C)*g^2 := by
    have hu' := mul_le_mul_of_nonneg_left (show (g^2)^2 ≤ g^2 by
      rw [sq (g^2)]; exact mul_le_of_le_one_right (sq_nonneg _) hg') (by positivity : 0 ≤ 2+C)
    linarith only [hw,hu']
  rw [← Tangent.Origin.square hn]
  have hi := zero_lt_one.trans_le hs.unit
  have hz : ε^2 ≤ τ*(4*(root N ^ 2)⁻¹) := by
    rw [← div_eq_mul_inv,← mul_div_assoc,le_div_iff₀ (by positivity)]
    change ε^2 * _ ≤ (ε*ℓ)^2 * 4
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ root N / 2)
        (show root N / 2 ≤ ℓ from (p.stretch_range hl ht).1) 2]) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hj hM) hz
    (sq_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 20480)).trans_eq (by ring)

end Critical.TwoLoop.Return.Difference.Fourth

