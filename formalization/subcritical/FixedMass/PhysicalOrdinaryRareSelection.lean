import FixedMass.PhysicalOrdinaryRarePoint
import FixedMass.RareOrdinaryPointLimit

/-! The positive-threshold rough event has the exact exponential cost
needed for the varying-sample profile selection. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

private theorem exists_strictMono_mem_eventually_rows {p : ℕ → ℕ → Prop}
    (h : ∀ k, ∀ᶠ n in atTop, p k n) : ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ k, p k (θ k) := by
  choose N hN using fun k ↦ eventually_atTop.1 (h k)
  let θ : ℕ → ℕ := Nat.rec (N 0) (fun k v ↦ max (v+1) (N (k+1)))
  exact ⟨θ,strictMono_nat_of_lt_succ (fun k ↦ (Nat.lt_succ_self _).trans_le (le_max_left _ _)),
    fun k ↦ hN k (θ k) (by cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _)⟩

set_option maxHeartbeats 1500000 in
theorem exists_physicalOrdinaryRarePoint_varying_measure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {m δ α strength c z₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hstrength : 0 < strength) (hz₀ : 0 < z₀)
    (L r z : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hr : ∀ n, 0 < r n) (hz : Tendsto z atTop (𝓝 z₀))
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hSc : ∀ᶠ n in atTop, r n ≤ 1 ∧ 2*Real.pi*r n ≤ 1 ∧ 4*(α*(r n)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/r n ∧ 0 < z n ∧ roughThreshold strength (L n) k₀ ≤ z n ∧ z n ≤ 1)
    (U : ∀ n, ScreeningPotentialSection (Ω n)) (o : ℕ → UnitTorus) :
    let K (n : ℕ) := cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)
    let ht (n : ℕ) := mul_pos hα (sq_pos_of_pos (hr n))
    let V (n : ℕ) (ω : Ω n) := effectivePotential (K n) ((U n).operator ω)
    (∀ n, ∀ᵐ ω ∂(μ n), physicalScreeningGapAt m hm (hr n) δ ((U n).operator ω)) →
    (∀ᶠ n in atTop, Real.exp (-(c*L n*(z n)^2)) ≤ (μ n).real (physicalRoughKernelGood (ht n) (r n) (z n) (V n) (o n))ᶜ) →
    ∃ (θ : ℕ → ℕ) (x y : ℕ → UnitTorus) (E : ∀ n, Set (Ω (θ n))) (D : ℝ),
      StrictMono θ ∧
      (∀ n, dist (x n) (o (θ n)) ≤ 3*r (θ n)) ∧
      (∀ᶠ n in atTop, dist (x n) (y n)/r (θ n) ≤ D) ∧
      (∀ a > c*z₀^2, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-(a*L (θ n)))) ≤ μ (θ n) (E n)) ∧
      ∀ n ω, ω ∈ E n →
        physicalScreeningGapAt m hm (hr (θ n)) δ ((U (θ n)).operator ω) ∧
        (1-1/((n:ℝ)+1))*z (θ n) <
          physicalRoughKernelEnvelope (ht (θ n)) (r (θ n)) (V (θ n) ω) (x n) (y n) := by
  intro K ht V hGap hBad
  obtain ⟨B,hB,hChoice⟩ := exists_eventually_physicalOrdinaryRarePoint_of_badRough hm hδ hα hstrength
  let e (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have he (k : ℕ) : 0 < e k := by dsimp only [e]; positivity
  let F (n : ℕ) (x y : UnitTorus) (ω : Ω n) :=
    (r n)^6*(1+dist x y/r n)^16*(physicalHeatSmoothedKernel (ht n) (V n ω) (x,y)).re
  let S (n : ℕ) (x y : UnitTorus) (k : ℕ) := {ω | (1-e k)*z n < |F n x y ω|}
  let p (k n : ℕ) := ∃ x y : UnitTorus, dist x (o n) ≤ 3*r n ∧ dist x y/r n ≤ (B+2)*(1+|Real.log (z n)|) ∧
    Real.exp (-((c+e k)*L n*(z n)^2)) < (μ n).real (S n x y k)
  have hp (k : ℕ) : ∀ᶠ n in atTop, p k n := by
    filter_upwards [hL (hChoice (he k) (he k)),hSc,hBad] with n hn hs hb
    exact hn (μ n) (hr n) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hk₀ hs.2.2.2.2.1
      hs.2.2.2.2.2.1 hs.2.2.2.2.2.2 (U n) (o n) (hGap n) hb
  obtain ⟨θ,hθ,hp'⟩ := exists_strictMono_mem_eventually_rows hp
  choose x y hX hDist hHit using hp'
  let G (n : ℕ) : Set (Ω n) := {ω | physicalScreeningGapAt m hm (hr n) δ ((U n).operator ω)}
  let E (n : ℕ) := S (θ n) (x n) (y n) n ∩ G (θ n)
  have hE (n : ℕ) : μ (θ n) (E n) = μ (θ n) (S (θ n) (x n) (y n) n) :=
    measure_inter_conull (by simpa only [G,ae_iff] using hGap (θ n))
  have hθT := hθ.tendsto_atTop
  have heT : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hZ := hz.comp hθT
  let D := (B+2)*(1+|Real.log z₀|)+1
  refine ⟨θ,x,y,E,D,hθ,hX,?_,?_,?_⟩
  · have hLog := (Real.continuousAt_log hz₀.ne').tendsto.comp hZ
    have h := ((tendsto_const_nhds (x := (1:ℝ))).add hLog.abs).const_mul (B+2)
    filter_upwards [h.eventually (Iio_mem_nhds (lt_add_one _))] with n hn
    exact (hDist n).trans hn.le
  · intro a ha
    have hT := ((tendsto_const_nhds (x := c)).add heT).mul (hZ.pow 2)
    rw [add_zero] at hT
    filter_upwards [hT.eventually (Iio_mem_nhds ha),(hL.comp hθT).eventually_ge_atTop (0:ℝ)] with n hn hLn
    rw [hE,← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    refine (Real.exp_le_exp.mpr ?_).trans (hHit n).le
    change (c+e n)*(z (θ n))^2 < a at hn
    have h := mul_le_mul_of_nonneg_right hn.le hLn
    exact neg_le_neg ((le_of_eq (show (c+e n)*L (θ n)*(z (θ n))^2 =
      (c+e n)*(z (θ n))^2*L (θ n) by ring)).trans h)
  · intro n ω hω
    refine ⟨hω.2,?_⟩
    change (1-e n)*z (θ n) < _
    refine (show (1-e n)*z (θ n) < |F (θ n) (x n) (y n) ω| from hω.1).trans_le ?_
    let Z := physicalHeatSmoothedKernel (ht (θ n)) (V (θ n) ω) (x n,y n)
    let W := (r (θ n))^6*(1+dist (x n) (y n)/r (θ n))^16
    change |W*Z.re| ≤ W*‖Z‖
    rw [abs_mul,abs_of_nonneg (show 0 ≤ W by dsimp only [W]; positivity)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm Z) (by dsimp only [W]; positivity)

end FixedMass
