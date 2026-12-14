import FixedMass.RareMarkedActualAddition
import FixedMass.RareMarkedLocalAdditionCompare

/-! A fixed physical screening term in the tested rare weak equation. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology FixedMass

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 350000
set_option maxRecDepth 3000

/-- Local agreement with the lifted active centers is enough for the
physical multiplication pairing, including the moving rare solution. -/
theorem tendsto_physical_centered_marked_local_addition (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (sample j n)) v⟫_ℂ).re)
    (A : ℕ → Set (Coordinates 4)) (A₀ : Set (Coordinates 4))
    (hA : ((∀ᶠ n in atTop, A n = ∅) ∧ A₀ = ∅) ∨
      ∃ (C : ℕ → NonemptyCompacts (Coordinates 4)) (C₀ : NonemptyCompacts (Coordinates 4)),
        (∀ᶠ n in atTop, (C n : Set (Coordinates 4)) = A n) ∧ (C₀ : Set (Coordinates 4)) = A₀ ∧
        Tendsto (fun n => hausdorffDist (C n : Set (Coordinates 4)) C₀) atTop (𝓝 0))
    (η : ℕ → ℝ) {η₀ B : ℝ} (hη₀ : 0 < η₀) (hB : 0 < B) (hη : Tendsto η atTop (𝓝 η₀)) (μ : ℝ)
    (hWeak : ∀ x y : EuclideanRealL2,
      Tendsto (fun p => ⟪x,d.centeredMarkedGram hm hα (fun j n => (U j n).operator (sample j n)) p y⟫_ℝ)
        rareIteratedLimit (𝓝 (μ*⟪x,y⟫_ℝ)))
    (a : ℕ × ℕ → Coordinates 4 → ℝ) (ha : ∀ p, Measurable (a p)) {D : ℝ} (hD : 0 ≤ D)
    (haBound : ∀ᶠ p in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖a p x‖ ≤ D)
    {χ : Coordinates 4 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (h₀ : ∀ x, 0 ≤ χ x) (h₁ : ∀ x, χ x ≤ 1)
    (haEq : ∀ᶠ p in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      χ x ≠ 0 → a p x = rareAddedPotential (A p.2) (η p.2) B x)
    (k u : EuclideanRealL2) (hk : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), χ x ≠ 1 → k x = 0)
    (z : ℕ × ℕ → EuclideanRealL2) :
    let W := d.centeredMarkedResponse hm hα (fun j n => (U j n).operator (sample j n))
    Tendsto (fun p => ‖z p-W p u‖) rareIteratedLimit (𝓝 0) →
    Tendsto (fun p => ∫ x,a p x*(W p k x*z p x)) rareIteratedLimit
      (𝓝 (μ*(∫ x,rareAddedPotential A₀ η₀ B x*(k x*u x)))) := by
  intro W hZ
  let C := (m+1+α⁻¹)/δ
  let E := 2*(η₀/2)⁻¹ ^ (2 : ℕ)
  let b (p : ℕ × ℕ) := rareAddedPotential (A p.2) (η p.2) B
  let w (p : ℕ × ℕ) := W p k
  let z' (p : ℕ × ℕ) := W p u
  let M := rareEuclideanCutoffMultiplication χ hχ.measurable h₀ h₁
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hW : ∀ᶠ p in rareIteratedLimit, ‖W p‖ ≤ C :=
    d.centeredMarkedResponse_eventually_norm_le hm hδ hα U sample hGap
  have hWk : ∀ᶠ p in rareIteratedLimit, ‖w p‖ ≤ C*‖k‖ := hW.mono fun p hp =>
    ((W p).le_opNorm k).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hM : M k = k := rareEuclideanCutoffMultiplication_eq_self_of_plateau hχ.measurable h₀ h₁ k hk
  have hComm : Tendsto (fun p => M (W p k)-W p (M k)) rareIteratedLimit (𝓝 0) := by
    have h := d.tendsto_rareCentered_marked_cutoff_commutator hm hδ hα U sample hGap hχ hχc h₀ h₁ k
    dsimp only [W,M,centeredMarkedResponse] at h ⊢
    with_reducible exact h
  have hExt : Tendsto (fun p => ‖w p-M (w p)‖) rareIteratedLimit (𝓝 0) :=
    tendsto_rareMarkedCutoff_exterior W M k hM hComm
  have hzNear : ∀ᶠ p in rareIteratedLimit, ‖z p-z' p‖ < 1 :=
    hZ.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hzBound : ∀ᶠ p in rareIteratedLimit, ‖z p‖ ≤ 1+C*‖u‖ := by
    filter_upwards [hW,hzNear] with p hp hNear
    have hZu : ‖z' p‖ ≤ C*‖u‖ :=
      ((W p).le_opNorm u).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    calc
      ‖z p‖ = ‖(z p-z' p)+z' p‖ := by rw [sub_add_cancel]
      _ ≤ ‖z p-z' p‖+‖z' p‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hNear.le hZu
  have hb (p : ℕ × ℕ) : Measurable (b p) := rareAddedPotential_measurable _ _ _
  have hbBound : ∀ᶠ p in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖b p x‖ ≤ E := by
    apply Filter.eventually_curry_iff.2
    refine .of_forall fun j => (hη.eventually (lt_mem_nhds (half_lt_self hη₀))).mono fun n hn => ?_
    refine .of_forall fun x => ?_
    have hηn : 0 < η n := (half_pos hη₀).trans hn
    have hInv := inv_anti₀ (half_pos hη₀) hn.le
    rw [show b (j,n) x = rareAddedPotential (A n) (η n) B x from rfl,
      Real.norm_of_nonneg (rareAddedPotential_nonneg _ _ _ _)]
    exact (rareAddedPotential_le _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hηn.le) hInv 2) (by norm_num))
  have hAbs := tendsto_rareMarkedAddedPotential_replace_right A η (B := B) hη₀ hη w z z' hWk hZ
  have hDiff : Tendsto (fun p => (∫ x,b p x*(w p x*z p x))-(∫ x,b p x*(w p x*z' p x)))
      rareIteratedLimit (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hAbs ε hε] with p hp
    simpa only [Real.dist_eq,sub_zero,abs_abs] using hp
  have hMarked := d.tendsto_physical_centered_marked_addedPotential_selected hm hδ hα U sample hGap
    A A₀ hA η hη₀ hB hη μ hWeak k u
  change Tendsto (fun p => ∫ x,b p x*(w p x*z' p x)) rareIteratedLimit _ at hMarked
  have hLocal := hMarked.add hDiff
  rw [add_zero] at hLocal
  have hPair : Tendsto (fun p => ∫ x,b p x*(w p x*z p x)) rareIteratedLimit
      (𝓝 (μ*(∫ x,rareAddedPotential A₀ η₀ B x*(k x*u x)))) := by
    refine hLocal.congr' (.of_forall fun p => ?_)
    change (∫ x,b p x*(w p x*z' p x))+
      ((∫ x,b p x*(w p x*z p x))-(∫ x,b p x*(w p x*z' p x))) = _
    ring
  exact tendsto_rareMarked_local_addition_transfer a b ha hb hD hE
    (add_nonneg zero_le_one (mul_nonneg hC (norm_nonneg _))) haBound hbBound
    hχ.measurable h₀ h₁ haEq w z hzBound hExt hPair

end RareRayleighScales
end FixedMass
