import PAM4D.BridgeDysonSum

/-! Joint measurability of the actual finite coefficients and of any
absolutely convergent positive-time Dyson series. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

private theorem chain_param_measurable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (p : ℝ → X → X → ℝ≥0∞) (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (n : ℕ) (g : A → Fin (n + 1) → ℝ) (hg : ∀ j, Measurable (fun a => g a j))
    (x y : A → X) (hx : Measurable x) (hy : Measurable y)
    (z : A → BridgeCoordinates X n) (hz : Measurable z) :
    Measurable (fun a => bridgeChain p n (g a) (x a) (y a) (z a)) := by
  induction n generalizing x y with
  | zero => exact hp.comp ((hg 0).prodMk (hx.prodMk hy))
  | succ n ih =>
    exact (hp.comp ((hg 0).prodMk (hx.prodMk (measurable_fst.comp hz)))).mul
      (ih (g := fun a j => g a j.succ) (x := fun a => (z a).1) (y := y)
        (z := fun a => (z a).2) (fun j => hg j.succ) (measurable_fst.comp hz) hy
        (measurable_snd.comp hz))

private theorem ordered_gaps_param_measurable {A : Type*} [MeasurableSpace A] (n : ℕ)
    (T : A → ℝ) (hT : Measurable T) (z : A → BridgeCoordinates ℝ n) (hz : Measurable z)
    (j : Fin (n + 1)) : Measurable (fun a => orderedBridgeGaps n (T a) (z a) j) := by
  induction n generalizing T with
  | zero => exact hT
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hT.sub (measurable_fst.comp hz)
    · exact ih (T := fun a => (z a).1) (z := fun a => (z a).2)
        (measurable_fst.comp hz) (measurable_snd.comp hz) j

private theorem time_simplex_param_measurable {A : Type*} [MeasurableSpace A] (n : ℕ)
    (T : A → ℝ) (hT : Measurable T) (z : A → BridgeCoordinates ℝ n) (hz : Measurable z) :
    MeasurableSet {a | z a ∈ bridgeTimeSimplex n (T a)} := by
  induction n generalizing T with
  | zero => simp [bridgeTimeSimplex]
  | succ n ih =>
    have hHead : Measurable (fun a => (z a).1) := measurable_fst.comp hz
    change MeasurableSet ({a | 0 < (z a).1} ∩ {a | (z a).1 < T a} ∩
      {a | (z a).2 ∈ bridgeTimeSimplex n (z a).1})
    exact ((measurableSet_lt measurable_const hHead).inter (measurableSet_lt hHead hT)).inter
      (ih (T := fun a => (z a).1) (z := fun a => (z a).2) hHead (measurable_snd.comp hz))

private theorem bridgeValue_param_measurable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (U : X → ℂ) (hU : Measurable U) (n : ℕ)
    (g : A → Fin (n + 1) → ℝ) (hg : ∀ j, Measurable (fun a => g a j))
    (x y : A → X) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a => bridgePotentialValue μ p U n (g a) (x a) (y a)) := by
  have hChain := chain_param_measurable (A := A × BridgeCoordinates X n) p hp n
    (fun z => g z.1) (fun j => (hg j).comp measurable_fst) (x ∘ Prod.fst) (y ∘ Prod.fst)
    (hx.comp measurable_fst) (hy.comp measurable_fst) Prod.snd measurable_snd
  have hTime : Measurable (fun a => ∑ j, g a j) := Finset.measurable_sum _ fun j _ => hg j
  have hDen : Measurable (fun a => p (∑ j, g a j) (x a) (y a)) := hp.comp (hTime.prodMk (hx.prodMk hy))
  have hDensity : Measurable (fun z : A × BridgeCoordinates X n =>
      finiteBridgeDensity p n (g z.1) (x z.1) (y z.1) z.2) := by
    simp only [finiteBridgeDensity, div_eq_mul_inv]
    exact hChain.mul (hDen.inv.comp measurable_fst)
  exact (hDensity.ennreal_toReal.smul ((bridgePotentialProduct_measurable U hU n).comp
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem bridgeDysonTerm_joint_measurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2)) (U : X → ℂ) (hU : Measurable U) (n : ℕ) :
    Measurable (fun z : ℝ × X × X => bridgeDysonTerm μ p U n z.1 z.2.1 z.2.2) := by
  let A := ℝ × X × X
  let D := A × BridgeCoordinates ℝ n
  let S : Set D := {z | z.2 ∈ bridgeTimeSimplex n z.1.1}
  have hT : Measurable (fun z : D => z.1.1) := measurable_fst.comp measurable_fst
  have hS : MeasurableSet S := time_simplex_param_measurable n _ hT _ measurable_snd
  let F (z : D) := bridgePotentialValue μ p U n (orderedBridgeGaps n z.1.1 z.2) z.1.2.1 z.1.2.2
  have hF : Measurable F := bridgeValue_param_measurable μ p hp U hU n _
    (ordered_gaps_param_measurable n _ hT _ measurable_snd) _ _
    (measurable_fst.comp (measurable_snd.comp measurable_fst)) (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hInt : Measurable (fun z : A => ∫ q, S.indicator F (z, q) ∂bridgeReference volume n) :=
    (hF.indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  have hEq (z : A) : (∫ q, S.indicator F (z, q) ∂bridgeReference volume n) =
      ∫ q in bridgeTimeSimplex n z.1, F (z, q) ∂bridgeReference volume n := by
    rw [← integral_indicator (bridgeTimeSimplex_measurable n z.1)]
    rfl
  have hTerm : Measurable (fun z : A => ∫ q in bridgeTimeSimplex n z.1, F (z, q) ∂bridgeReference volume n) := by
    simpa only [hEq] using hInt
  exact hp.ennreal_toReal.smul hTerm

/-- Positive-time representative of the Dyson sum, set to zero at
nonpositive times for a jointly measurable time-localized kernel. -/
def bridgeDysonKernelPositive {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (z : ℝ × X × X) : ℂ :=
  if 0 < z.1 then bridgeDysonKernel μ p U z.1 z.2.1 z.2.2 else 0

theorem bridgeDysonKernelPositive_joint_measurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2)) (U : X → ℂ) (hU : Measurable U)
    (hSum : ∀ {t : ℝ}, 0 < t → ∀ x y, Summable (fun n => bridgeDysonTerm μ p U n t x y)) :
    Measurable (bridgeDysonKernelPositive μ p U) := by
  let A := ℝ × X × X
  let F (n : ℕ) (z : A) := if 0 < z.1 then bridgeDysonTerm μ p U n z.1 z.2.1 z.2.2 else 0
  have hF (n : ℕ) : Measurable (F n) := Measurable.ite
    (measurableSet_lt measurable_const measurable_fst) (bridgeDysonTerm_joint_measurable μ p hp U hU n) measurable_const
  refine measurable_of_tendsto_metrizable (f := fun n z => ∑ j ∈ Finset.range n, F j z)
    (fun n => Finset.measurable_sum _ fun i _ => hF i) (tendsto_pi_nhds.2 fun z => ?_)
  by_cases hz : 0 < z.1
  · simpa only [F, bridgeDysonKernelPositive, if_pos hz, bridgeDysonKernel] using
      (hSum hz z.2.1 z.2.2).hasSum.tendsto_sum_nat
  · simp only [F, bridgeDysonKernelPositive, if_neg hz, Finset.sum_const_zero]
    exact tendsto_const_nhds

private theorem bridgePotentialProduct_family_measurable {X D : Type*}
    [MeasurableSpace X] [MeasurableSpace D]
    {U : D → X → ℂ} (hU : Measurable (Function.uncurry U)) (n : ℕ) :
    Measurable (fun z : D × BridgeCoordinates X n => bridgePotentialProduct (U z.1) n z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (hU.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (ih.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

private theorem bridgeValue_family_measurable {X A D : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace D]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (U : D → X → ℂ) (hU : Measurable (Function.uncurry U)) (d : A → D) (hd : Measurable d)
    (n : ℕ) (g : A → Fin (n + 1) → ℝ) (hg : ∀ j, Measurable (fun a => g a j))
    (x y : A → X) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a => bridgePotentialValue μ p (U (d a)) n (g a) (x a) (y a)) := by
  have hChain := chain_param_measurable (A := A × BridgeCoordinates X n) p hp n
    (fun z => g z.1) (fun j => (hg j).comp measurable_fst) (x ∘ Prod.fst) (y ∘ Prod.fst)
    (hx.comp measurable_fst) (hy.comp measurable_fst) Prod.snd measurable_snd
  have hTime : Measurable (fun a => ∑ j, g a j) := Finset.measurable_sum _ fun j _ => hg j
  have hDen : Measurable (fun a => p (∑ j, g a j) (x a) (y a)) := hp.comp (hTime.prodMk (hx.prodMk hy))
  have hDensity : Measurable (fun z : A × BridgeCoordinates X n =>
      finiteBridgeDensity p n (g z.1) (x z.1) (y z.1) z.2) := by
    simp only [finiteBridgeDensity, div_eq_mul_inv]
    exact hChain.mul (hDen.inv.comp measurable_fst)
  have hPot := (bridgePotentialProduct_family_measurable hU n).comp
    ((hd.comp measurable_fst).prodMk (measurable_snd : Measurable (Prod.snd : A × BridgeCoordinates X n → _)))
  exact (hDensity.ennreal_toReal.smul hPot).stronglyMeasurable.integral_prod_right'.measurable

/-- Every finite Dyson coefficient is jointly measurable in spacetime
and in any measurable parameter of its potential. -/
theorem bridgeDysonTerm_family_measurable {X D : Type*} [MeasurableSpace X] [MeasurableSpace D]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (U : D → X → ℂ) (hU : Measurable (Function.uncurry U)) (n : ℕ) :
    Measurable (fun z : D × (ℝ × X × X) => bridgeDysonTerm μ p (U z.1) n z.2.1 z.2.2.1 z.2.2.2) := by
  let A := D × (ℝ × X × X)
  let Q := A × BridgeCoordinates ℝ n
  let S : Set Q := {z | z.2 ∈ bridgeTimeSimplex n z.1.2.1}
  have hT : Measurable (fun z : Q => z.1.2.1) := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hS : MeasurableSet S := time_simplex_param_measurable n _ hT _ measurable_snd
  let F (z : Q) := bridgePotentialValue μ p (U z.1.1) n (orderedBridgeGaps n z.1.2.1 z.2) z.1.2.2.1 z.1.2.2.2
  have hF : Measurable F := bridgeValue_family_measurable μ p hp U hU _ (measurable_fst.comp measurable_fst) n _
    (ordered_gaps_param_measurable n _ hT _ measurable_snd) _ _
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hInt : Measurable (fun z : A => ∫ q, S.indicator F (z, q) ∂bridgeReference volume n) :=
    (hF.indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  have hEq (z : A) : (∫ q, S.indicator F (z, q) ∂bridgeReference volume n) =
      ∫ q in bridgeTimeSimplex n z.2.1, F (z, q) ∂bridgeReference volume n := by
    rw [← integral_indicator (bridgeTimeSimplex_measurable n z.2.1)]
    rfl
  have hTerm : Measurable (fun z : A => ∫ q in bridgeTimeSimplex n z.2.1, F (z, q) ∂bridgeReference volume n) := by
    simpa only [hEq] using hInt
  exact (hp.comp measurable_snd).ennreal_toReal.smul hTerm

/-- A Borel extension of the positive-time Dyson series from its
absolute-convergence set. -/
def bridgeDysonKernelAbsolute {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (z : ℝ × X × X) : ℂ := by
  classical
  exact if (∑' n, ‖bridgeDysonTerm μ p U n z.1 z.2.1 z.2.2‖ₑ) < ∞
    then bridgeDysonKernelPositive μ p U z else 0

theorem bridgeDysonKernelAbsolute_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (z : ℝ × X × X)
    (h : 0 < z.1 → Summable (fun n => ‖bridgeDysonTerm μ p U n z.1 z.2.1 z.2.2‖)) :
    bridgeDysonKernelAbsolute μ p U z = bridgeDysonKernelPositive μ p U z := by
  by_cases ht : 0 < z.1
  · have hs : (∑' n, ‖bridgeDysonTerm μ p U n z.1 z.2.1 z.2.2‖ₑ) ≠ ∞ :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr (h ht)
    simp only [bridgeDysonKernelAbsolute, if_pos (lt_top_iff_ne_top.mpr hs)]
  · simp [bridgeDysonKernelAbsolute, bridgeDysonKernelPositive, ht]

theorem bridgeDysonKernelAbsolute_family_measurable {X D : Type*} [MeasurableSpace X] [MeasurableSpace D]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (U : D → X → ℂ) (hU : Measurable (Function.uncurry U)) :
    Measurable (fun z : D × (ℝ × X × X) => bridgeDysonKernelAbsolute μ p (U z.1) z.2) := by
  classical
  let F (n : ℕ) (z : D × (ℝ × X × X)) := bridgeDysonTerm μ p (U z.1) n z.2.1 z.2.2.1 z.2.2.2
  have hF (n : ℕ) : Measurable (F n) := bridgeDysonTerm_family_measurable μ p hp U hU n
  let ok (z : D × (ℝ × X × X)) : Prop := 0 < z.2.1 ∧ (∑' n, ‖F n z‖ₑ) < ∞
  have hOK : MeasurableSet {z | ok z} :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (Measurable.ennreal_tsum (fun n => (hF n).enorm)) measurable_const)
  let G (N : ℕ) (z : D × (ℝ × X × X)) := if ok z then ∑ n ∈ Finset.range N, F n z else 0
  have hG (N : ℕ) : Measurable (G N) :=
    Measurable.ite hOK (Finset.measurable_sum _ (fun n _ => hF n)) measurable_const
  apply measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.mpr fun z => ?_)
  by_cases h : ok z
  · have hSum : Summable (fun n => ‖F n z‖) :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp h.2.ne
    have hFin : (∑' n, ‖bridgeDysonTerm μ p (U z.1) n z.2.1 z.2.2.1 z.2.2.2‖ₑ) < ∞ := h.2
    simpa only [G, if_pos h, bridgeDysonKernelAbsolute, if_pos hFin, bridgeDysonKernelPositive,
      if_pos h.1, bridgeDysonKernel] using hSum.of_norm.hasSum.tendsto_sum_nat
  · have hzero : bridgeDysonKernelAbsolute μ p (U z.1) z.2 = 0 := by
      by_cases ht : 0 < z.2.1
      · exact if_neg (fun hs => h ⟨ht, hs⟩)
      · simp [bridgeDysonKernelAbsolute, bridgeDysonKernelPositive, ht]
    simpa only [G, if_neg h, hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

end PAM4D
