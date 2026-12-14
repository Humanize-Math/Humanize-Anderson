import FixedMass.RareHeatPolynomials
import FixedMass.RareHeatContinuity

/-! Scalar inequalities between mixtures of heat multipliers pass to
norm comparisons for the actual Euclidean heat operators. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {L : ℝ} [Fact (0 < L)]

def rareTorusComplexify (L : ℝ) [Fact (0 < L)] :
    TorusRealL2 L →L[ℝ] PhysicalTorusL2 L :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (PAMTorus L))

theorem rareTorusComplexify_norm (f : TorusRealL2 L) :
    ‖rareTorusComplexify L f‖ = ‖f‖ := by
  have h : ⇑(rareTorusComplexify L f) =ᵐ[(volume : Measure (PAMTorus L))]
      fun x => (f x : ℂ) := Complex.ofRealCLM.coeFn_compLpL f
  rw [Lp.norm_def,Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (h.mono fun _ hx => hx ▸ Complex.norm_real _))

private theorem rareTorusHeat_zero (L : ℝ) [Fact (0 < L)] : torusFourierHeat (L := L) 0 le_rfl = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  simp only [torusFourierHeat_repr,torusHeatSymbol,zero_mul,Complex.ofReal_zero,neg_zero,Complex.exp_zero,one_mul]
  rfl

theorem rareTorusHeat_real (t : ℝ) (ht : 0 ≤ t) (f : TorusRealL2 L) :
    rareTorusComplexify L (rareTorusRealHeat t ht f) =
      torusFourierHeat t ht (rareTorusComplexify L f) := by
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    rw [← rareRealOperator_torusFourierHeat,rareTorusHeat_zero,rareRealOperator_one]
    rfl
  apply Lp.ext
  let g := rareTorusComplexify L f
  have hC : ⇑g =ᵐ[(volume : Measure (PAMTorus L))] fun x => (f x : ℂ) := Complex.ofRealCLM.coeFn_compLpL f
  have hR : ⇑(rareTorusComplexify L (rareTorusRealHeat t ht f)) =ᵐ[(volume : Measure (PAMTorus L))]
      fun x => (rareTorusRealHeat t ht f x : ℂ) := Complex.ofRealCLM.coeFn_compLpL _
  have hK := torusHeatIntegralOperator_coe t h g
  rw [torusHeatIntegralOperator_eq_fourier t h] at hK
  filter_upwards [hR,rareTorusRealHeat_coe h f,hK] with x hx hxe hy
  rw [hx,hxe,hy]
  change ((∫ y : PAMTorus L, compactTorusHeat4 L t (x-y)*f y : ℝ) : ℂ) =
    ∫ y : PAMTorus L, (compactTorusHeat4 L t (x-y) : ℂ)*g y
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hC] with y hy'
  rw [hy',Complex.ofReal_mul]

private theorem rareTorusFourier_normSq (f : PhysicalTorusL2 L) :
    HasSum (fun k : Grid 4 => ‖(torusOperatorFourierBasis L).repr f k‖ ^ (2 : ℕ)) (‖f‖ ^ (2 : ℕ)) := by
  let e := (torusOperatorFourierBasis L).repr
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (e f)
  change HasSum (fun k ↦ ‖e f k‖ ^ (2 : ℝ≥0∞).toReal) (‖e f‖ ^ (2 : ℝ≥0∞).toReal) at h
  rw [ENNReal.toReal_ofNat,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at h
  simpa only [e.norm_map,Real.rpow_natCast] using h

private theorem rareTorusHeat_sum_norm_le
    {I J : Type} (P : Finset I) (Q : Finset J) (a s : I → ℝ) (b t : J → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ j, 0 ≤ t j)
    (hOrder : ∀ x : ℝ, 0 ≤ x →
      |∑ i ∈ P, a i * Real.exp (-(s i*x))| ≤ |∑ j ∈ Q, b j * Real.exp (-(t j*x))|)
    (f : TorusRealL2 L) :
    ‖∑ i ∈ P, a i • rareTorusRealHeat (s i) (hs i) f‖ ≤
      ‖∑ j ∈ Q, b j • rareTorusRealHeat (t j) (ht j) f‖ := by
  let u := rareTorusComplexify L f
  let A := ∑ i ∈ P, a i • rareTorusRealHeat (s i) (hs i) f
  let B := ∑ j ∈ Q, b j • rareTorusRealHeat (t j) (ht j) f
  let e := (torusOperatorFourierBasis L).repr
  have hRep {V : Type} (S : Finset V) (v r : V → ℝ) (hr : ∀ j, 0 ≤ r j) (k : Grid 4) :
      e (rareTorusComplexify L (∑ j ∈ S, v j • rareTorusRealHeat (r j) (hr j) f)) k =
        ((∑ j ∈ S, v j * Real.exp (-(r j * squareSum (periodicFrequency L k)))) : ℝ) * e u k := by
    simp only [map_sum,map_smul,rareTorusHeat_real,lp.coeFn_sum,Finset.sum_apply]
    rw [Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change e ((v j : ℂ) • torusFourierHeat (r j) (hr j) u) k = _
    have hSym : torusHeatSymbol L (r j) k =
        (Real.exp (-(r j * squareSum (periodicFrequency L k))) : ℂ) := by
      simp only [torusHeatSymbol,Complex.ofReal_exp,Complex.ofReal_neg]
    simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,e,torusFourierHeat_repr,hSym,
      ← mul_assoc,Complex.ofReal_mul]
  have hAt (k : Grid 4) : ‖e (rareTorusComplexify L A) k‖ ≤ ‖e (rareTorusComplexify L B) k‖ := by
    dsimp only [A,B]
    rw [hRep P a s hs k,hRep Q b t ht k,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hOrder _ (squareSum_nonneg _)) (norm_nonneg _)
  have hA := rareTorusFourier_normSq (rareTorusComplexify L A)
  have hB := rareTorusFourier_normSq (rareTorusComplexify L B)
  have hSum := hA.summable.tsum_le_tsum (fun k => pow_le_pow_left₀ (norm_nonneg _) (hAt k) 2) hB.summable
  rw [hA.tsum_eq,hB.tsum_eq,rareTorusComplexify_norm,rareTorusComplexify_norm] at hSum
  exact le_of_not_gt fun h => (not_lt_of_ge hSum) (pow_lt_pow_left₀ h (norm_nonneg _) (by decide))

private theorem tendsto_rareCenteredHeatAtTime (t : ℝ) (ht : 0 ≤ t) (f : EuclideanRealL2)
    (L : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => @centeredTorusOperator (L n) (hL₀ n) (@rareTorusRealHeat (L n) (hL₀ n) t ht) f)
      atTop (𝓝 (rareEuclideanHeatAtTime t f)) := by
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    rw [rareEuclideanHeatAtTime,dif_neg (lt_irrefl _)]
    change Tendsto _ atTop (𝓝 f)
    refine (tendsto_centeredTorusL2Embedding_restriction L hL₀ hL f).congr' (.of_forall fun n => ?_)
    letI : Fact (0 < L n) := hL₀ n
    change _ = centeredTorusOperator (rareTorusRealHeat (L := L n) 0 le_rfl) f
    rw [← rareRealOperator_torusFourierHeat,rareTorusHeat_zero,rareRealOperator_one,
      rareCenteredTorusRestriction_eq_adjoint]
    rfl
  · rw [rareEuclideanHeatAtTime,dif_pos h]
    exact tendsto_rareCenteredHeat_strong L (fun _ => t) hL₀ (fun _ => h) h hL tendsto_const_nhds f

/-- Every pointwise spectral comparison between finite real linear
combinations of heat kernels transfers to the corresponding (L^2) norm. -/
theorem rareEuclideanHeat_sum_norm_le
    {I J : Type} (P : Finset I) (Q : Finset J) (a s : I → ℝ) (b t : J → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ j, 0 ≤ t j)
    (hOrder : ∀ x : ℝ, 0 ≤ x →
      |∑ i ∈ P, a i * Real.exp (-(s i*x))| ≤ |∑ j ∈ Q, b j * Real.exp (-(t j*x))|)
    (f : EuclideanRealL2) :
    ‖∑ i ∈ P, a i • rareEuclideanHeatAtTime (s i) f‖ ≤
      ‖∑ j ∈ Q, b j • rareEuclideanHeatAtTime (t j) f‖ := by
  let L (n : ℕ) : ℝ := n+1
  have hL₀ (n : ℕ) : Fact (0 < L n) := ⟨by dsimp only [L]; positivity⟩
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [(tendsto_atTop.1 tendsto_natCast_atTop_atTop) r] with n hn
    dsimp only [L]
    linarith only [hn]
  have hT {V : Type} (S : Finset V) (v r : V → ℝ) (hr : ∀ i, 0 ≤ r i) :
      Tendsto (fun n => ∑ i ∈ S, v i • @centeredTorusOperator (L n) (hL₀ n)
        (@rareTorusRealHeat (L n) (hL₀ n) (r i) (hr i)) f)
        atTop (𝓝 (∑ i ∈ S, v i • rareEuclideanHeatAtTime (r i) f)) :=
    tendsto_finset_sum _ (fun j _ => (tendsto_rareCenteredHeatAtTime (r j) (hr j) f L hL₀ hL).const_smul (v j))
  refine le_of_tendsto_of_tendsto' (hT P a s hs).norm (hT Q b t ht).norm fun n => ?_
  letI : Fact (0 < L n) := hL₀ n
  let E := centeredTorusL2Embedding (L n)
  let f' := E.toContinuousLinearMap.adjoint f
  have hMap {V : Type} (S : Finset V) (v r : V → ℝ) (hr : ∀ i, 0 ≤ r i) :
      (∑ i ∈ S, v i • (centeredTorusOperator (rareTorusRealHeat (L := L n) (r i) (hr i))) f) =
        E (∑ i ∈ S, v i • rareTorusRealHeat (r i) (hr i) f') := by
    simp only [centeredTorusOperator,ContinuousLinearMap.comp_apply,map_sum,map_smul,E,f']
    rfl
  rw [hMap P a s hs,hMap Q b t ht,E.norm_map,E.norm_map]
  exact rareTorusHeat_sum_norm_le P Q a s b t hs ht hOrder f'

end FixedMass
