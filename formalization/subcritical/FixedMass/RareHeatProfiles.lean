import FixedMass.RareHeatPolynomials

/-! Strong convergence for continuous functions of the heat multiplier. The
limit is a fixed Euclidean operator, independent of the approximating tori. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology Polynomial

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev RareHeatInterval : Type := Icc (0 : ℝ) 1

variable {L : ℝ} [Fact (0 < L)]

def rareHeatIntervalValue (L m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) (k : Grid 4) :
    RareHeatInterval :=
  ⟨freeHeatSymbol t (rareMassiveTorusFrequency L m k), (freeHeatSymbol_pos _ _).le,
    freeHeatSymbol_le_one ht (add_nonneg hm (squareSum_nonneg _))⟩

def rareTorusHeatProfile (F : C(RareHeatInterval,ℝ)) (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  torusFourierMultiplier (fun k => (F (rareHeatIntervalValue L m t hm ht k) : ℂ))
    (norm_nonneg F) (fun k => by rw [Complex.norm_real]; exact F.norm_coe_le_norm _)

theorem rareTorusHeatProfile_repr (F : C(RareHeatInterval,ℝ)) (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (f : PhysicalTorusL2 L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (rareTorusHeatProfile (L := L) F m t hm ht f) k =
      (F (rareHeatIntervalValue L m t hm ht k) : ℂ) * (torusOperatorFourierBasis L).repr f k :=
  torusFourierMultiplier_repr _ _ _ f k

theorem rareTorusHeatProfile_norm_le (F : C(RareHeatInterval,ℝ)) (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    ‖rareTorusHeatProfile (L := L) F m t hm ht‖ ≤ ‖F‖ :=
  torusFourierMultiplier_norm_le _ _ _

theorem rareTorusHeatPolynomial_sub_profile_norm_le
    (F : C(RareHeatInterval,ℝ)) (p : ℝ[X]) {d m t : ℝ}
    (hd : 0 ≤ d) (hm : 0 ≤ m) (ht : 0 < t)
    (hp : ∀ x : RareHeatInterval, |p.eval (x : ℝ) - F x| ≤ d) :
    ‖rareTorusHeatPolynomial (L := L) m t ht p - rareTorusHeatProfile F m t hm ht.le‖ ≤ d := by
  let c (k : Grid 4) := ((p.eval (rareHeatIntervalValue L m t hm ht.le k : ℝ) -
    F (rareHeatIntervalValue L m t hm ht.le k) : ℝ) : ℂ)
  refine rareTorusOperator_norm_le_of_repr _ c hd ?_ fun f k => ?_
  · intro k
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hp _
  · simp only [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
      rareTorusHeatPolynomial_repr,rareTorusHeatProfile_repr,← sub_mul,c,Complex.ofReal_sub]
    rfl

private theorem rareTorusHeatPolynomial_sub_norm_le
    (p q : ℝ[X]) {d m t : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ m) (ht : 0 < t)
    (hp : ∀ x : RareHeatInterval, |p.eval (x : ℝ) - q.eval (x : ℝ)| ≤ d) :
    ‖rareTorusHeatPolynomial (L := L) m t ht p - rareTorusHeatPolynomial m t ht q‖ ≤ d := by
  let c (k : Grid 4) := ((p.eval (rareHeatIntervalValue L m t hm ht.le k : ℝ) -
    q.eval (rareHeatIntervalValue L m t hm ht.le k : ℝ) : ℝ) : ℂ)
  refine rareTorusOperator_norm_le_of_repr _ c hd ?_ fun f k => ?_
  · intro k
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hp _
  · simp only [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
      rareTorusHeatPolynomial_repr,← sub_mul,c,Complex.ofReal_sub]
    rfl

private theorem rareEuclideanHeatPolynomial_sub_norm_le
    (p q : ℝ[X]) {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t)
    (hp : ∀ x : RareHeatInterval, |p.eval (x : ℝ) - q.eval (x : ℝ)| ≤ d) :
    ‖rareEuclideanHeatPolynomial ht p - rareEuclideanHeatPolynomial ht q‖ ≤ d := by
  let L (n : ℕ) : ℝ := n+1
  have hL₀ (n : ℕ) : Fact (0 < L n) := ⟨by dsimp only [L]; positivity⟩
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [(tendsto_atTop.1 tendsto_natCast_atTop_atTop) r] with n hn
    dsimp only [L]
    linarith only [hn]
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro f
  have hp' := tendsto_rareCenteredHeatPolynomial L (fun _ => 0) (fun _ => t) hL₀ (fun _ => ht)
    ht hL tendsto_const_nhds tendsto_const_nhds p f
  have hq' := tendsto_rareCenteredHeatPolynomial L (fun _ => 0) (fun _ => t) hL₀ (fun _ => ht)
    ht hL tendsto_const_nhds tendsto_const_nhds q f
  change ‖rareEuclideanHeatPolynomial ht p f - rareEuclideanHeatPolynomial ht q f‖ ≤ _
  refine le_of_tendsto' (hp'.sub hq').norm fun n => ?_
  letI : Fact (0 < L n) := hL₀ n
  let A := rareTorusHeatPolynomial (L := L n) 0 t ht p
  let B := rareTorusHeatPolynomial (L := L n) 0 t ht q
  change ‖rareCenteredRealize A f - rareCenteredRealize B f‖ ≤ _
  rw [← ContinuousLinearMap.sub_apply,← map_sub]
  refine ((rareCenteredRealize (A-B)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (rareCenteredRealize_norm_le _).trans (rareTorusHeatPolynomial_sub_norm_le p q hd le_rfl ht hp)

/-- Every continuous profile of the heat symbol converges strongly to one
operator defined by operator-norm polynomial approximation in Euclidean space. -/
theorem exists_rareEuclideanHeatProfile (F : C(RareHeatInterval,ℝ)) {t : ℝ} (ht : 0 < t) :
    ∃ H : EuclideanRealL2 →L[ℝ] EuclideanRealL2,
      ‖H‖ ≤ ‖F‖ ∧
      ∀ (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hm₀ : ∀ n, 0 ≤ m n) (hs₀ : ∀ n, 0 < s n),
      Tendsto L atTop atTop → Tendsto m atTop (𝓝 0) → Tendsto s atTop (𝓝 t) →
      ∀ f : EuclideanRealL2,
        Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
          (@rareTorusHeatProfile (L n) (hL₀ n) F (m n) (s n) (hm₀ n) (hs₀ n).le) f) atTop (𝓝 (H f)) := by
  let d (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
  have hd (n : ℕ) : 0 < d n := by dsimp only [d]; positivity
  have hdLim : Tendsto d atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
      refine tendsto_atTop.2 fun r => ?_
      filter_upwards [(tendsto_atTop.1 tendsto_natCast_atTop_atTop) r] with n hn
      linarith only [hn]
    exact tendsto_inv_atTop_zero.comp h
  choose p hp using fun n => exists_polynomial_near_continuousMap 0 1 F (d n) (hd n)
  have hp' (n : ℕ) (x : RareHeatInterval) : |(p n).eval (x : ℝ) - F x| ≤ d n := by
    have h := ContinuousMap.norm_coe_le_norm ((p n).toContinuousMapOn (Icc (0 : ℝ) 1) - F) x
    exact h.trans (hp n).le
  let B (n : ℕ) := rareEuclideanHeatPolynomial ht (p n)
  have hB (n j : ℕ) : dist (B n) (B j) ≤ d n + d j := by
    rw [dist_eq_norm]
    apply rareEuclideanHeatPolynomial_sub_norm_le _ _ (add_nonneg (hd n).le (hd j).le) ht
    intro x
    exact (abs_sub_le _ (F x) _).trans (add_le_add (hp' n x) ((abs_sub_comm (F x) ((p j).eval (x : ℝ))).trans_le (hp' j x)))
  have hBC : CauchySeq B := Metric.cauchySeq_iff.2 fun ε hε => by
    have h := (hdLim.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    exact ⟨N,fun n hn j hj => (hB n j).trans_lt (by linarith only [hN n hn,hN j hj])⟩
  obtain ⟨H,hH⟩ := cauchySeq_tendsto_of_complete hBC
  have hConv (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hm₀ : ∀ n, 0 ≤ m n) (hs₀ : ∀ n, 0 < s n)
      (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
      (f : EuclideanRealL2) :
      Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
        (@rareTorusHeatProfile (L n) (hL₀ n) F (m n) (s n) (hm₀ n) (hs₀ n).le) f) atTop (𝓝 (H f)) := by
    let J (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusHeatProfile (L n) (hL₀ n) F (m n) (s n) (hm₀ n) (hs₀ n).le)
    let A (j n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusHeatPolynomial (L n) (hL₀ n) (m n) (s n) (hs₀ n) (p j))
    have hA (j : ℕ) : Tendsto (fun n => A j n f) atTop (𝓝 (B j f)) :=
      tendsto_rareCenteredHeatPolynomial L m s hL₀ hs₀ ht hL hm hs (p j) f
    have hAJ (j n : ℕ) : dist (J n f) (A j n f) ≤ (d j) * ‖f‖ := by
      letI : Fact (0 < L n) := hL₀ n
      let Q := rareTorusHeatPolynomial (L := L n) (m n) (s n) (hs₀ n) (p j)
      let R := rareTorusHeatProfile (L := L n) F (m n) (s n) (hm₀ n) (hs₀ n).le
      change dist (rareCenteredRealize R f) (rareCenteredRealize Q f) ≤ _
      rw [dist_comm,dist_eq_norm,← ContinuousLinearMap.sub_apply,← map_sub]
      refine ((rareCenteredRealize (Q-R)).le_opNorm _).trans ?_
      exact mul_le_mul_of_nonneg_right ((rareCenteredRealize_norm_le _).trans
        (rareTorusHeatPolynomial_sub_profile_norm_le F (p j) (hd j).le (hm₀ n) (hs₀ n) (hp' j))) (norm_nonneg _)
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hε₃ : 0 < ε/3 := by positivity
    have hf' : Tendsto (fun j => B j f) atTop (𝓝 (H f)) := (ContinuousLinearMap.apply ℝ _ f).continuous.tendsto H |>.comp hH
    have hD : Tendsto (fun j => d j * ‖f‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hdLim.mul_const ‖f‖
    obtain ⟨j,hj,hj'⟩ := ((hD.eventually (gt_mem_nhds hε₃)).and ((Metric.tendsto_nhds.mp hf') (ε/3) hε₃)).exists
    filter_upwards [((Metric.tendsto_nhds.mp (hA j)) (ε/3) hε₃)] with n hn
    have hTri := dist_triangle (J n f) (A j n f) (H f)
    have hTri' := dist_triangle (A j n f) (B j f) (H f)
    change (d j) * ‖f‖ < ε/3 at hj
    change dist (J n f) (H f) < ε
    linarith only [hAJ j n,hj,hj',hn,hTri,hTri']
  refine ⟨H,?_,hConv⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  let L (n : ℕ) : ℝ := n+1
  have hL₀ (n : ℕ) : Fact (0 < L n) := ⟨by dsimp only [L]; positivity⟩
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [(tendsto_atTop.1 tendsto_natCast_atTop_atTop) r] with n hn
    dsimp only [L]
    linarith only [hn]
  have h := hConv L (fun _ => 0) (fun _ => t) hL₀ (fun _ => le_rfl) (fun _ => ht)
    hL tendsto_const_nhds tendsto_const_nhds f
  refine le_of_tendsto' h.norm fun n => ?_
  letI : Fact (0 < L n) := hL₀ n
  let A := rareTorusHeatProfile (L := L n) F 0 t le_rfl ht.le
  change ‖rareCenteredRealize A f‖ ≤ _
  exact ((rareCenteredRealize A).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((rareCenteredRealize_norm_le A).trans (rareTorusHeatProfile_norm_le F 0 t le_rfl ht.le))
    (norm_nonneg _))

end FixedMass
