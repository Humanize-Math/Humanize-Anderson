import FixedMass.RareWeightedPhysicalProbes
import FixedMass.RareSelectedWeightedApproximation

/-! The selected configuration provides both the common Gaussian profile
and the nonlinear error needed by the tested weak equation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
theorem exists_weighted_approximation_of_rare_selected_readout
    {Ω : ℕ → Type*} (d : RareWeightedProbeFamily)
    (θ : ℕ → ℕ) (hθ : StrictMono θ) (ω : ∀ n : ℕ, Ω (θ n))
    (η t : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1) (ht : ∀ j, 0 < t j)
    (hηlim : Tendsto η atTop (𝓝 0))
    {A q C barη : ℝ} (hA : 0 < A) (hq : 0 < q) (hC : 0 ≤ C) (hbarη : 0 < barη)
    (hLo : ∀ j, A*q^j ≤ η j) (p : ℕ)
    (S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (W : ℕ → ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (h : EuclideanRealL2) (ρ : ℕ → ℕ → ℝ) (hρ : ∀ j, Tendsto (ρ j) atTop (𝓝 (η j)))
    (Y : RareWeightedTestIndex → ∀ n, Ω n → ℝ)
    (X : ∀ n, Ω n → ℕ → ℝ) (E : RareWeightedTestIndex → ℕ → ℝ)
    (hE : ∀ i, η i.1 < barη → Tendsto (E i) atTop (𝓝 0)) :
    let D (i : ℕ) := rareLinearDiagonal (ht (rareWeightedProbeIndex i).1) (t (rareWeightedProbeIndex i).1)
      (d.leftLp i) (d.rightLp i)
    let Z (i : RareWeightedTestIndex) (n : ℕ) (p : Ω n) := X n p (Encodable.encode i)
    let a (i : RareWeightedTestIndex) := rareWeightedProbeNorm (d.test i.2.1 i.2.2.2.1)*
      rareWeightedProbeNorm (d.test i.2.2.1 i.2.2.2.2)
    let Bad (i : RareWeightedTestIndex) (n : ℕ) :=
      if η i.1 < barη then
        {w | C*(ρ i.1 n)^2*(1+|Real.log (ρ i.1 n)|)^p*a i+E i n < ‖Y i n w-Z i n w‖}
      else ∅
    (∀ i,Tendsto (fun n ↦ X (θ n) (ω n) i) atTop (𝓝 ⟪D i,h⟫_ℝ)) →
    (∀ k, ∀ᶠ n in atTop, ω n ∉ rareWeightedExclusions Bad k (θ n)) →
    (∀ j R i, Tendsto (fun n ↦ W j n (d.asLp R i)) atTop (𝓝 (S j (d.asLp R i)))) →
    (∀ j R Q i k, ∀ᶠ n in atTop,
      ⟪W j n (d.asLp R i),d.asLp Q k⟫_ℝ = Y (j,R,Q,i,k) (θ n) (ω n)) →
    ∃ C' ≥ 0, ∀ k : RareWeakPDETest, ∃ B ≥ 0,
      ∀ (j : ℕ) (v : EuclideanRealL2) (f : Coordinates 4 → ℝ) (F : ℝ),
        Continuous f → HasCompactSupport f → ⇑v =ᵐ[volume] f → 0 ≤ F →
        (∀ x, (1+‖x‖)^12*‖f x‖ ≤ F) →
        let H := rareEuclideanHeatAtTime (t j)
        ‖⟪S j k.asLp,v⟫_ℝ-(∫ x,h x*(H k.asLp x*H v x))‖ ≤ C'*(η j)^2*((j:ℝ)+1)^p*B*F := by
  intro D Z a Bad hG hGood hStrong hReadout
  let G (j R Q i k n : ℕ) := Z (j,R,Q,i,k) (θ n) (ω n)
  have hErr := eventually_rareWeighted_bound_on_retained_samples θ ω η ρ barη C p Y Z a E hGood
  have hLim (j R Q i k : ℕ) : Tendsto (G j R Q i k) atTop
      (𝓝 ⟪rareLinearDiagonal (ht j) (t j) (d.asLp R i) (d.asLp Q k),h⟫_ℝ) := by
    simpa only [G,Z,D,RareWeightedProbeFamily.leftLp,RareWeightedProbeFamily.rightLp,
      rareWeightedProbeIndex_encode] using hG (Encodable.encode ((j,R,Q,i,k) : RareWeightedTestIndex))
  refine d.exists_weighted_approximation_on_selected_samples η t hη hη₁ ht hA hq hC hLo p S W h
    (fun j n ↦ ρ j (θ n)) (fun j ↦ (hρ j).comp hθ.tendsto_atTop) G hLim hStrong ?_
  filter_upwards [hηlim.eventually (Iio_mem_nhds hbarη)] with j hj
  intro R Q i k
  let m : RareWeightedTestIndex := (j,R,Q,i,k)
  refine ⟨E m ∘ θ,(hE m hj).comp hθ.tendsto_atTop,?_⟩
  filter_upwards [hErr m hj,hReadout j R Q i k] with n he hn
  rw [hn]
  exact he

end FixedMass
