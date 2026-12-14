import PAM4D.TaggedStochasticTrajectory
import PAM4D.PhysicalPropagatorTerminal
import PAM4D.WilsonClock

/-!
# Actual resolvent endpoint of the finite tagged stochastic path
-/

open Filter Function Finset MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

private theorem continuous_finiteVertex_coeff {R : Type*} [NormedRing R]
    (U : R[X]) (M n : ℕ) : Continuous (fun K : R => (finiteVertex (M + 1) U (C K)).coeff n) := by
  have hMul {p q : R → R[X]}
      (hp : ∀ n, Continuous (fun K => (p K).coeff n)) (hq : ∀ n, Continuous (fun K => (q K).coeff n)) (k : ℕ) :
      Continuous (fun K => (p K * q K).coeff k) := by
    simp only [coeff_mul]
    exact continuous_finset_sum _ (fun j _ => (hp j.1).mul (hq j.2))
  have hC (k : ℕ) : Continuous (fun K : R => (C K).coeff k) := by
    by_cases hk : k = 0
    · simpa only [hk, coeff_C_zero] using (continuous_id : Continuous (fun x : R => x))
    · simpa only [coeff_C, if_neg hk] using (continuous_const : Continuous (fun _ : R => (0 : R)))
  have hU (k : ℕ) : Continuous (fun _ : R => U.coeff k) := continuous_const
  have hPow (j k : ℕ) : Continuous (fun K : R => ((U * C K) ^ j).coeff k) := by
    induction j generalizing k with
    | zero => simpa only [pow_zero] using (continuous_const : Continuous (fun _ : R => (1 : R[X]).coeff k))
    | succ j ih =>
      simp only [pow_succ]
      exact hMul ih (hMul hU hC) k
  simp only [finiteVertex_eq_sum, finset_sum_coeff]
  exact continuous_finset_sum _ (fun j _ => hMul (hPow j) hU n)

private theorem uvOrderedCumulant_tendsto_atTop {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (P : Measure Ω) (X : ℝ → V → Ω → ℂ) (Y : V → Ω → ℂ) (B : Ω → ℝ)
    (hX : ∀ t i, Measurable (X t i)) (hPt : ∀ i ω, Tendsto (fun t => X t i ω) atTop (𝓝 (Y i ω)))
    (hB : ∀ᶠ t in atTop, ∀ i ω, ‖X t i ω‖ ≤ B ω)
    (hMom : ∀ n : ℕ, Integrable (fun ω => B ω ^ n) P) :
    Tendsto (fun t => uvOrderedCumulant P (X t)) atTop (𝓝 (uvOrderedCumulant P Y)) := by
  unfold uvOrderedCumulant
  apply tendsto_finset_sum
  intro p _
  apply tendsto_const_nhds.mul
  apply tendsto_finset_prod
  intro b _
  let d := Fintype.card (UVDependentBlock p b)
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => B ω ^ d)
    (.of_forall fun t => (Finset.measurable_prod _ fun i _ => hX t i.1).aestronglyMeasurable) ?_
    (hMom d) (.of_forall fun ω => tendsto_finset_prod _ fun i _ => hPt i.1 ω)
  filter_upwards [hB] with t ht
  exact .of_forall fun ω => by
    rw [norm_prod]
    refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ht i.1 ω)).trans_eq ?_
    simp [d]

private theorem uvBoundedVertexCoefficient_tail_envelope {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (G Q : ℂ[X]) (M : ℕ) (K : ℝ → C(T, ℂ) →L[ℂ] C(T, ℂ)) (Kend : C(T, ℂ) →L[ℂ] C(T, ℂ))
    (hK : Tendsto K atTop (𝓝 Kend)) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ d : ℕ, ∀ᶠ t in atTop, ∀ (A : C(T, ℂ)) n, n ≤ M →
      ‖(finiteVertex (M + 1) (uvBoundedPotential A G Q) (C (K t))).coeff n‖ ≤ c * (1 + ‖A‖) ^ d := by
  let C₀ := 1 + ‖Kend‖
  let K' (a : ℝ) := if ‖K a⁻¹‖ ≤ C₀ then K a⁻¹ else Kend
  have hK' (a : ℝ) : ‖K' a‖ ≤ C₀ := by
    unfold K'
    split_ifs with h
    · exact h
    · exact le_add_of_nonneg_left zero_le_one
  obtain ⟨c,hc,d,hd⟩ := (uvBoundedVertexCoefficient_local_envelope (T := T) G Q M K' (fun _ => 0)
    (s := 0) (ε := 1) (k := C₀) (h := 1) (le_add_of_nonneg_right (norm_nonneg _)) le_rfl
    (fun t _ => hK' t) (fun _ _ => by simp)).2
  have hKBound : ∀ᶠ t in atTop, ‖K t‖ ≤ C₀ :=
    (hK.norm.eventually (Iio_mem_nhds (lt_one_add _))).mono fun _ ht => ht.le
  refine ⟨c,hc,d,?_⟩
  filter_upwards [hKBound, eventually_gt_atTop (1 : ℝ)] with t ht ht₁
  intro A n hn
  have ht₀ : 0 < t := zero_lt_one.trans ht₁
  have hball : t⁻¹ ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ ht₁
  have he : K' t⁻¹ = K t := by simp [K', ht]
  simpa only [he] using (hd (t⁻¹) hball A n hn).1

set_option maxHeartbeats 500000 in
private theorem uvTestedVertexCumulant_tendsto_atTop {Ω V T : Type*} [MeasurableSpace Ω] [Fintype V]
    [TopologicalSpace T] [CompactSpace T] (P : Measure Ω) (G Q : V → ℂ[X]) (M : ℕ) (n : V → Fin (M + 1))
    (K : V → ℝ → C(T, ℂ) →L[ℂ] C(T, ℂ)) (Kend : V → C(T, ℂ) →L[ℂ] C(T, ℂ))
    (hK : ∀ i, Tendsto (K i) atTop (𝓝 (Kend i)))
    (ev : V → (C(T, ℂ) →L[ℂ] C(T, ℂ)) →L[ℂ] ℂ)
    (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) :
    let X (t : ℝ) (i : V) (ω : Ω) := ev i ((finiteVertex (M + 1) (uvBoundedPotential (A ω) (G i) (Q i))
      (C (K i t))).coeff (n i : ℕ))
    let Y (i : V) (ω : Ω) := ev i ((finiteVertex (M + 1) (uvBoundedPotential (A ω) (G i) (Q i))
      (C (Kend i))).coeff (n i : ℕ))
    Tendsto (fun t => uvOrderedCumulant P (X t)) atTop (𝓝 (uvOrderedCumulant P Y)) := by
  intro X Y
  have hPt (i : V) (ω : Ω) : Tendsto (fun t => X t i ω) atTop (𝓝 (Y i ω)) := by
    let R := C(T, ℂ) →L[ℂ] C(T, ℂ)
    let g (D : R) : R := (finiteVertex (M + 1) (uvBoundedPotential (A ω) (G i) (Q i)) (C D)).coeff (n i : ℕ)
    have hg : Continuous g := continuous_finiteVertex_coeff (R := R)
      (uvBoundedPotential (A ω) (G i) (Q i)) M (n i : ℕ)
    have hTest : Continuous (fun D : R => ev i (g D)) := (ev i).continuous.comp hg
    exact hTest.continuousAt.tendsto.comp (hK i)
  have hXm (t : ℝ) (i : V) : Measurable (X t i) := by
    have h := (uvBoundedVertexCoefficient_local_envelope (T := T) (G i) (Q i) M (fun _ => K i t) (fun _ => 0)
      (s := 0) (ε := 1) (k := 1 + ‖K i t‖) (h := 1) (le_add_of_nonneg_right (norm_nonneg _)) le_rfl
      (fun _ _ => le_add_of_nonneg_left zero_le_one) (fun _ _ => by simp)).1 0 (n i : ℕ) |>.1
    exact (((ev i).continuous.comp h).comp_stronglyMeasurable hA).measurable
  have hB (i : V) := uvBoundedVertexCoefficient_tail_envelope (G i) (Q i) M (K i) (Kend i) (hK i)
  choose c hc d hd using hB
  let c' (i : V) : ℝ := ‖ev i‖ * c i
  let C₁ : ℝ := 1 + ∑ i, c' i
  let d₁ := ∑ i, d i
  let B (ω : Ω) := C₁ * (1 + ‖A ω‖) ^ d₁
  have hc' (i : V) : 0 ≤ c' i := mul_nonneg (norm_nonneg (ev i)) (zero_le_one.trans (hc i))
  have hCsum (i : V) : c' i ≤ C₁ := by
    calc
      c' i ≤ ∑ j : V, c' j := single_le_sum (f := c') (fun j _ => hc' j) (mem_univ i)
      _ ≤ C₁ := le_add_of_nonneg_left zero_le_one
  have hdSum (i : V) : d i ≤ d₁ := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hC₀ : 0 ≤ C₁ := add_nonneg zero_le_one (sum_nonneg fun i _ => hc' i)
  have hBI (j : ℕ) : Integrable (fun ω => B ω ^ j) P := by
    simpa only [B, mul_pow, ← pow_mul] using (hMom (d₁ * j)).const_mul (C₁ ^ j)
  have hTail := eventually_all.mpr hd
  have hEV : ∀ᶠ t in atTop, ∀ i ω, ‖X t i ω‖ ≤ B ω := by
    filter_upwards [hTail] with t ht
    intro i ω
    have hCoef := ht i (A ω) (n i : ℕ) (Nat.le_of_lt_succ (n i).isLt)
    have hPow : (1 + ‖A ω‖) ^ d i ≤ (1 + ‖A ω‖) ^ d₁ :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (hdSum i)
    calc
      _ ≤ ‖ev i‖ * ‖(finiteVertex (M + 1) (uvBoundedPotential (A ω) (G i) (Q i))
        (C (K i t))).coeff (n i : ℕ)‖ := (ev i).le_opNorm _
      _ ≤ ‖ev i‖ * (c i * (1 + ‖A ω‖) ^ d i) := mul_le_mul_of_nonneg_left hCoef (norm_nonneg (ev i))
      _ ≤ B ω := by
        rw [← mul_assoc]
        exact mul_le_mul (hCsum i) hPow (by positivity) hC₀
  exact uvOrderedCumulant_tendsto_atTop P X Y B hXm hPt hEV hBI

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω}
variable (L : ℝ) [Fact (0 < L)] {u : ℂ}

/-- Replace the finite-time physical heat path by its true terminal
resolvent in both slots of every retained coefficient. -/
def taggedPhysicalStochasticTerminalSlot4 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (hm : ∀ i, 0 < (m i * u).re) (G Q : V → ℂ[X]) (M : ℕ) (n : V → Fin (M + 1))
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) : ℂ :=
  uvOrderedCumulant P (fun i ω =>
    let K := angledConvolutionResolvent4 L hu huRe (m i) (hm i)
    let W := finiteVertex (M + 1) (uvBoundedPotential (A ω) (G i) (Q i)) (C K)
    uvBoundedConvolution volume (J i) (hJI i) (W.coeff (n i : ℕ) (f i)) (x i))

theorem taggedPhysicalStochasticSlot4_tendsto_terminal (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (hm : ∀ i, 0 < (m i * u).re) {G Q : V → ℂ[X]}
    (M : ℕ) (n : V → Fin (M + 1))
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) :
    Tendsto (taggedPhysicalStochasticSlot4 (P := P) L hu huRe m G Q M n J f hJI x A) atTop
      (𝓝 (taggedPhysicalStochasticTerminalSlot4 (P := P) L hu huRe m hm G Q M n J f hJI x A)) := by
  let T := PAMTorus L
  let Ops := C(T, ℂ) →L[ℂ] C(T, ℂ)
  let K (i : V) (t : ℝ) : Ops := angledConvolutionPath4 L hu huRe (m i) t
  let Kend (i : V) : Ops := angledConvolutionResolvent4 L hu huRe (m i) (hm i)
  let QJ (i : V) := uvBoundedConvolution volume (J i) (hJI i)
  let ev (i : V) := (ContinuousMap.evalCLM ℂ (x i)).comp ((QJ i).comp
    (ContinuousLinearMap.apply ℂ C(T, ℂ) (f i)))
  have hK (i : V) : Tendsto (K i) atTop (𝓝 (Kend i)) :=
    angledConvolutionPath4_tendsto_resolvent L hu huRe (m i) (hm i)
  exact uvTestedVertexCumulant_tendsto_atTop P G Q M n K Kend hK ev A hA hMom

/-- The retained operator cumulant at the actual resolvent endpoint. -/
def taggedPhysicalStochasticTerminal4 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (label : V → Fin 2) (m : V → ℂ) (hm : ∀ i, 0 < (m i * u).re) (G Q : V → ℂ[X]) (M : ℕ)
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) : TaggedL1Algebra M :=
  ∑ n : V → Fin (M + 1), taggedPhysicalStochasticTerminalSlot4 (P := P) L hu huRe m hm G Q M n J f hJI x A •
    taggedSlotMonomial M label (fun i => (n i : ℕ))

/-- The finite tag trajectory converges to the physical resolvent in
its authentic coefficient norm. -/
theorem taggedPhysicalStochasticPath4_tendsto_terminal (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (label : V → Fin 2) (m : V → ℂ) (hm : ∀ i, 0 < (m i * u).re) {G Q : V → ℂ[X]}
    (M : ℕ)
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) :
    Tendsto (taggedPhysicalStochasticPath4 (P := P) L hu huRe label m G Q M J f hJI x A) atTop
      (𝓝 (taggedPhysicalStochasticTerminal4 (P := P) L hu huRe label m hm G Q M J f hJI x A)) := by
  unfold taggedPhysicalStochasticPath4 taggedPhysicalStochasticTerminal4
  exact tendsto_finset_sum _ (fun n _ =>
    (taggedPhysicalStochasticSlot4_tendsto_terminal (P := P) L hu huRe m hm M n J f hJI x A hA hMom).smul
      tendsto_const_nhds)

/-- The actual Wilson left limit is the resolvent endpoint, so a bound
obtained on the open terminal clock passes to the stochastic terminal
covariance itself. -/
theorem taggedPhysicalStochasticPath4_wilson_tendsto_terminal (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (label : V → Fin 2) (m : V → ℂ) (hm : ∀ i, 0 < (m i * u).re) {G Q : V → ℂ[X]}
    (M : ℕ)
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) (ε ρ γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t => taggedPhysicalStochasticPath4 (P := P) L hu huRe label m G Q M J f hJI x A
      (wilsonHeatTime ε ρ γ t)) (𝓝[<] (wilsonFullEnd ε ρ γ))
      (𝓝 (taggedPhysicalStochasticTerminal4 (P := P) L hu huRe label m hm G Q M J f hJI x A)) :=
  (taggedPhysicalStochasticPath4_tendsto_terminal (P := P) L hu huRe label m hm M J f hJI x A hA hMom).comp
    (wilsonHeatTime_tendsto_terminal ε ρ γ hγ)

end PAM4D
