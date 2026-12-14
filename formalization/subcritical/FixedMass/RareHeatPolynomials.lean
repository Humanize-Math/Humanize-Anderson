import FixedMass.RareHeatSpectral
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Polynomial functions of the free heat operator and their physical
strong limits on growing centered tori. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology Polynomial

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {L : ℝ} [Fact (0 < L)]

def rareCenteredRealize :
    (PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) →ₗ[ℝ] (EuclideanRealL2 →L[ℝ] EuclideanRealL2) where
  toFun A := centeredTorusOperator (rareRealOperator A)
  map_add' A B := by
    change centeredTorusOperator (rareRealOperator (A + B)) =
      centeredTorusOperator (rareRealOperator A) + centeredTorusOperator (rareRealOperator B)
    rw [map_add]
    ext f : 1
    simp only [centeredTorusOperator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,map_add]
  map_smul' c A := by
    change centeredTorusOperator (rareRealOperator (c • A)) = c • centeredTorusOperator (rareRealOperator A)
    rw [map_smul]
    ext f : 1
    exact centeredTorusOperator_real_smul c (rareRealOperator A) f

theorem rareCenteredRealize_norm_le (A : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) :
    ‖rareCenteredRealize A‖ ≤ ‖A‖ :=
  (centeredTorusOperator_norm_le _).trans (rareRealOperator_norm_le A)

theorem rareTorusOperator_norm_le_of_repr
    (A : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) (c : Grid 4 → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ k, ‖c k‖ ≤ B)
    (hA : ∀ f k, (torusOperatorFourierBasis L).repr (A f) k = c k * (torusOperatorFourierBasis L).repr f k) :
    ‖A‖ ≤ B := by
  have hEq : A = torusFourierMultiplier c hB hc := by
    ext f : 1
    apply (torusOperatorFourierBasis L).repr.injective
    ext k
    rw [hA,torusFourierMultiplier_repr]
  rw [hEq]
  exact torusFourierMultiplier_norm_le _ _ _

def rareTorusHeatPower (m t : ℝ) (ht : 0 < t) (k : ℕ) :
    PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  rareTorusMassiveHeat m ((k : ℝ)*t) (mul_nonneg (Nat.cast_nonneg k) ht.le)

theorem rareTorusHeatPower_repr (m t : ℝ) (ht : 0 < t) (j : ℕ)
    (f : PhysicalTorusL2 L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (rareTorusHeatPower (L := L) m t ht j f) k =
      (((freeHeatSymbol t (rareMassiveTorusFrequency L m k)) ^ j : ℝ) : ℂ) *
        (torusOperatorFourierBasis L).repr f k := by
  rw [rareTorusHeatPower,rareTorusMassiveHeat_repr,freeHeatSymbol,freeHeatSymbol,← Real.exp_nat_mul]
  congr 3
  ring

theorem rareTorusHeatPower_zero (m t : ℝ) (ht : 0 < t) : rareTorusHeatPower (L := L) m t ht 0 = 1 := by
  ext f : 1
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  rw [rareTorusHeatPower_repr,pow_zero,Complex.ofReal_one,one_mul]
  rfl

def rareEuclideanHeatPower {t : ℝ} (ht : 0 < t) (k : ℕ) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  if h : k = 0 then 1 else rareEuclideanHeat
    (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) ht : 0 < (k : ℝ)*t)

theorem tendsto_rareCenteredHeatPower
    (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ n, 0 < s n) {t : ℝ}
    (ht : 0 < t) (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (k : ℕ) (f : EuclideanRealL2) :
    Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusHeatPower (L n) (hL₀ n) (m n) (s n) (hs₀ n) k) f)
      atTop (𝓝 (rareEuclideanHeatPower ht k f)) := by
  by_cases hk : k = 0
  · subst k
    rw [rareEuclideanHeatPower,dif_pos rfl]
    change Tendsto _ atTop (𝓝 f)
    refine (tendsto_centeredTorusL2Embedding_restriction L hL₀ hL f).congr' (.of_forall fun n => ?_)
    letI : Fact (0 < L n) := hL₀ n
    change centeredTorusL2Embedding (L n) (rareCenteredTorusRestriction (L n) f) =
      centeredTorusOperator (rareRealOperator (rareTorusHeatPower (m n) (s n) (hs₀ n) 0)) f
    rw [rareTorusHeatPower_zero,rareRealOperator_one,rareCenteredTorusRestriction_eq_adjoint]
    rfl
  · rw [rareEuclideanHeatPower,dif_neg hk]
    let q (n : ℕ) := (k : ℝ)*s n
    have hq : Tendsto q atTop (𝓝 ((k : ℝ)*t)) := hs.const_mul (k : ℝ)
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hq₀ (n : ℕ) : 0 < q n := mul_pos hk' (hs₀ n)
    have h := tendsto_rareCenteredHeat_strong L q hL₀ hq₀ (mul_pos hk' ht) hL hq f
    have hc : Tendsto (fun n => Real.exp (-(q n*m n))) atTop (𝓝 1) := by
      simpa only [mul_zero,neg_zero,Real.exp_zero,Function.comp_def] using
        (Real.continuous_exp.tendsto (-((k : ℝ)*t*0))).comp (hq.mul hm).neg
    have H := hc.smul h
    simp only [one_smul] at H
    refine H.congr' (.of_forall fun n => ?_)
    letI : Fact (0 < L n) := hL₀ n
    change _ = centeredTorusOperator (rareRealOperator (rareTorusMassiveHeat (m n) (q n) (hq₀ n).le)) f
    rw [rareTorusMassiveHeat,show (Real.exp (-(q n*m n)) : ℂ) • torusFourierHeat (L := L n) (q n) (hq₀ n).le =
      (Real.exp (-(q n*m n)) : ℝ) • torusFourierHeat (L := L n) (q n) (hq₀ n).le from rfl,
      map_smul,centeredTorusOperator_real_smul,rareRealOperator_torusFourierHeat]

def rareTorusHeatPolynomial (m t : ℝ) (ht : 0 < t) (p : ℝ[X]) :
    PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  p.sum fun j c => c • rareTorusHeatPower m t ht j

def rareEuclideanHeatPolynomial {t : ℝ} (ht : 0 < t) (p : ℝ[X]) :
    EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  p.sum fun j c => c • rareEuclideanHeatPower ht j

theorem rareTorusHeatPolynomial_repr (m t : ℝ) (ht : 0 < t) (p : ℝ[X])
    (f : PhysicalTorusL2 L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (rareTorusHeatPolynomial (L := L) m t ht p f) k =
      ((p.eval (freeHeatSymbol t (rareMassiveTorusFrequency L m k)) : ℝ) : ℂ) *
        (torusOperatorFourierBasis L).repr f k := by
  rw [rareTorusHeatPolynomial,Polynomial.eval_eq_sum]
  simp only [Polynomial.sum,ContinuousLinearMap.sum_apply,map_sum,lp.coeFn_sum,Finset.sum_apply]
  rw [Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  change (torusOperatorFourierBasis L).repr
    ((p.coeff j : ℂ) • rareTorusHeatPower m t ht j f) k = _
  simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,rareTorusHeatPower_repr,
    ← mul_assoc,Complex.ofReal_mul]

theorem tendsto_rareCenteredHeatPolynomial
    (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ n, 0 < s n) {t : ℝ}
    (ht : 0 < t) (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (p : ℝ[X]) (f : EuclideanRealL2) :
    Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusHeatPolynomial (L n) (hL₀ n) (m n) (s n) (hs₀ n) p) f)
      atTop (𝓝 (rareEuclideanHeatPolynomial ht p f)) := by
  unfold rareTorusHeatPolynomial rareEuclideanHeatPolynomial Polynomial.sum
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  refine tendsto_finset_sum _ fun k _ => ?_
  exact (tendsto_rareCenteredHeatPower L m s hL₀ hs₀ ht hL hm hs k f).const_smul (p.coeff k)

end FixedMass
