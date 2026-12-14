import FixedMass.RareCenteredScaledMultiplication
import FixedMass.RareL2TestConvergence
import FixedMass.RareWeakLimitTesting
import FixedMass.RareKatoApproximation

/-! Locally uniform convergence of the physical multipliers passes to
the compactly supported tests of the weak resolvent equation. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 3500 in
theorem tendsto_rareOrdinary_local_multiplier_test
    {Ω : Type*} [MeasurableSpace Ω] (L : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n))
    (W : ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (y : ℕ → EuclideanRealL2) (u h : EuclideanRealL2) (k : RareWeakPDETest)
    {B : ℝ} (hB : 0 ≤ B) (hY : ∀ n, ‖y n‖ ≤ B)
    (hWeak : ∀ g : EuclideanRealL2, Tendsto (fun n ↦ ⟪g,y n⟫_ℝ) atTop (𝓝 ⟪g,u⟫_ℝ))
    (hSupp : ∀ n, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 (L n) → y n x = 0) :
    let a (n : ℕ) (x : Coordinates 4) := ((L n)^2)⁻¹*(W n).value (ω n,torusProjection4 1 ((L n)⁻¹ • x))
    let V (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
      (((((L n)^2)⁻¹:ℝ):ℂ) • @rareTransportOperator (L n) (hL₀ n) ((W n).operator (ω n)))
    (∀ M (e : ℝ), 0 < e → ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∈ closedBall (0:Coordinates 4) M → |a n x-h x| < e) →
    Tendsto (fun n ↦ ⟪k.asLp,V n (y n)⟫_ℝ) atTop (𝓝 (∫ x,h x*(k.value x*u x))) := by
  intro a V hLocal
  obtain ⟨D,_,hk⟩ := exists_rareWeakPDETest_bound k
  obtain ⟨M,hM⟩ := k.compact.isBounded.subset_closedBall (0:Coordinates 4)
  have hK : ⇑k.asLp =ᵐ[volume] k.value := MemLp.coeFn_toLp _
  have hg : MemLp (fun x ↦ h x*k.value x) 2 (volume : Measure (Coordinates 4)) := by
    refine ((Lp.memLp h).norm.const_mul D).mono'
      ((Lp.memLp h).aestronglyMeasurable.mul k.smooth.continuous.aestronglyMeasurable) ?_
    exact .of_forall fun x ↦ (norm_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left (hk x) (norm_nonneg _)).trans_eq (mul_comm _ _))
  let G := hg.toLp (fun x ↦ h x*k.value x)
  have hG : ⇑G =ᵐ[volume] (fun x ↦ h x*k.value x) := hg.coeFn_toLp
  have hV (n : ℕ) : ⇑(V n (y n)) =ᵐ[volume] (fun x ↦ a n x*y n x) := by
    letI : Fact (0 < L n) := hL₀ n
    exact rareCenteredScaledMultiplication_coe (L n) (((L n)^2)⁻¹) ((W n).operator (ω n))
      (fun z ↦ (W n).value (ω n,z)) ((W n).operator_coe (ω n)) (y n) (hSupp n)
  have hGpair : ⟪G,u⟫_ℝ = ∫ x,h x*(k.value x*u x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    change u x*G x = _
    rw [hx]
    ring
  let X (n : ℕ) := ⟪k.asLp,V n (y n)⟫_ℝ
  let Y (n : ℕ) := ⟪G,y n⟫_ℝ
  have hYlim : Tendsto Y atTop (𝓝 (∫ x,h x*(k.value x*u x))) := hGpair ▸ hWeak G
  have hDiff : Tendsto (fun n ↦ X n-Y n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    refine tendsto_order.2 ⟨fun e he ↦ .of_forall fun n ↦ he.trans_le (abs_nonneg _),fun e he ↦ ?_⟩
    let η := e/(B*‖k.asLp‖+1)
    have hC : 0 ≤ B*‖k.asLp‖ := mul_nonneg hB (norm_nonneg _)
    have hη : 0 < η := div_pos he (by linarith only [hC])
    have hη' : η*(B*‖k.asLp‖) < e := by
      exact ((mul_lt_mul_of_pos_left (lt_add_one (B*‖k.asLp‖)) hη).trans_eq
        (div_mul_cancel₀ _ (by positivity : B*‖k.asLp‖+1 ≠ 0)))
    filter_upwards [hLocal M η hη] with n hn
    let F (x : Coordinates 4) := V n (y n) x*k.asLp x-y n x*G x
    have hInt : Integrable F :=
      ((Lp.memLp (V n (y n))).integrable_mul (Lp.memLp k.asLp)).sub
        ((Lp.memLp (y n)).integrable_mul (Lp.memLp G))
    have hProd : Integrable (fun x : Coordinates 4 ↦ |y n x*k.asLp x|) := by
      simpa only [Real.norm_eq_abs] using ((Lp.memLp (y n)).integrable_mul (Lp.memLp k.asLp)).norm
    have hEq : X n-Y n = ∫ x,F x := by
      unfold X Y
      rw [L2.inner_def,L2.inner_def]
      change (∫ x,V n (y n) x*k.asLp x) - (∫ x,y n x*G x) = _
      exact (integral_sub ((Lp.memLp (V n (y n))).integrable_mul (Lp.memLp k.asLp))
        ((Lp.memLp (y n)).integrable_mul (Lp.memLp G))).symm
    have hPoint : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), |F x| ≤ η*|y n x*k.asLp x| := by
      filter_upwards [hV n,hG,hK,hn] with x hxV hxG hxK hxNear
      change |V n (y n) x*k.asLp x-y n x*G x| ≤ _
      rw [hxV,hxG,← hxK,show a n x*y n x*k.asLp x-y n x*(h x*k.asLp x) =
        (a n x-h x)*(y n x*k.asLp x) by ring,abs_mul]
      by_cases hx : k.value x=0
      · simp [hxK,hx]
      · exact mul_le_mul_of_nonneg_right (hxNear (hM (subset_tsupport _ hx))).le (abs_nonneg _)
    rw [hEq]
    calc
      _ ≤ ∫ x,|F x| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
      _ ≤ ∫ x,η*|y n x*k.asLp x| := integral_mono_ae (by simpa only [Real.norm_eq_abs] using hInt.norm)
        (hProd.const_mul η) hPoint
      _ = η*(∫ x,|y n x*k.asLp x|) := integral_const_mul _ _
      _ ≤ η*(B*‖k.asLp‖) := mul_le_mul_of_nonneg_left ((integral_abs_rareL2_mul_le (y n) k.asLp).trans
        (mul_le_mul_of_nonneg_right (hY n) (norm_nonneg _))) hη.le
      _ < e := hη'
  simpa only [sub_add_cancel,zero_add,X] using hDiff.add hYlim

end FixedMass
