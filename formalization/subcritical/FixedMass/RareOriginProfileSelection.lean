import FixedMass.RareOriginGaussianLaw
import FixedMass.RareOriginNoiseTestLimit
import FixedMass.RareHilbertSelection

/-! Bounded-zoom rare-event selection for actual microscopic probes
at a prescribed countable set of centered points. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

theorem rareOrigin_profile_selection_of_exclusions {Ω : Type*} [MeasurableSpace Ω]
    (φ : UnitTorusMollifier) (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (W : ∀ n, WhiteNoiseLaw (volume : Measure UnitTorus) (P n))
    (ε r : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hr₀ : ∀ n, 0 < r n) (hr₁ : ∀ n, r n ≤ 1)
    (hLog : Tendsto (fun n => logCutoff (ε n)) atTop atTop)
    {s : ℝ} (hs : 0 < s) (hScale : Tendsto (fun n => ε n/r n) atTop (𝓝 s))
    (x : ℕ → Coordinates 4)
    (hFar : ∀ i, ∀ᶠ n in atTop, ‖x i‖+(ε n/r n)*φ.radius < ((1 : ℝ)/r n)/2)
    (strength : ℝ) {cost : ℝ} (hCost : 0 ≤ cost)
    (A : ℕ → Set Ω)
    (hA : ∀ a > cost, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a*logCutoff (ε n))) ≤ P n (A n))
    (Bad : ℕ → ℕ → Set Ω)
    (hBad : ∀ j, ∃ b > cost, ∀ᶠ n in atTop, P n (Bad j n) ≤
      ENNReal.ofReal (Real.exp (-b*logCutoff (ε n)))) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Ω) (u : EuclideanRealL2), StrictMono ρ ∧
      (∀ n, ω n ∈ A (ρ n)) ∧ ‖u‖ ≤ Real.sqrt (2*cost*strength^2) ∧
      (∀ i, Tendsto (fun n => rareOriginNoiseValue φ (W (ρ n)) strength (ε (ρ n)) (r (ρ n)) (x i) (ω n))
        atTop (𝓝 (rareMollifiedOriginProfile φ s u (x i)))) ∧
      ∀ j, ∀ᶠ n in atTop, ω n ∉ Bad j (ρ n) := by
  let L (n : ℕ) := logCutoff (ε n)
  let X (n : ℕ) (ω : Ω) (i : ℕ) := rareOriginNoiseValue φ (W n) strength (ε n) (r n) (x i) ω
  let f (i : ℕ) := rareOriginNoiseTest φ hs (x i)
  let fN (n i : ℕ) := rareOriginNoiseTest φ (div_pos (hε₀ n) (hr₀ n)) (x i)
  have hI (F : Finset ℕ) (q : F → ℚ) (n : ℕ) (θ : ℝ) :
      Integrable (fun ω => Real.exp ((θ*L n)*∑ i : F, (q i : ℝ)*X n ω i)) (P n) :=
    rareOrigin_gaussian_integrable_exp φ (W n) (hε₀ n) (fun i : F => x i)
      (fun i => (q i : ℝ)) strength (r n) (θ*L n)
  have hM (F : Finset ℕ) (q : F → ℚ) (θ e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop,
      mgf (fun ω => ∑ i : F, (q i : ℝ)*X n ω i) (P n) (θ*L n) ≤
      Real.exp ((θ^2*(strength^2*‖∑ i : F, (q i : ℝ) • f i‖^2)/2+e)*L n) := by
    have hT (i : F) : Tendsto (fun n => (q i : ℝ) • fN n i) atTop (𝓝 ((q i : ℝ) • f i)) :=
      (tendsto_rareOriginNoiseTest_scale φ hs (fun n => ε n/r n)
        (fun n => div_pos (hε₀ n) (hr₀ n)) hScale (x i)).const_smul (q i : ℝ)
    have hSum := (tendsto_finset_sum (Finset.univ : Finset F) (fun i _ => hT i)).norm.pow 2
    have hLim : Tendsto (fun n => θ^2*(strength^2*‖∑ i : F, (q i : ℝ) • fN n i‖^2)/2)
        atTop (𝓝 (θ^2*(strength^2*‖∑ i : F, (q i : ℝ) • f i‖^2)/2)) :=
      ((hSum.const_mul (strength^2)).const_mul (θ^2)).div_const 2
    have hFar' : ∀ᶠ n in atTop, ∀ i : F, ‖x i‖+(ε n/r n)*φ.radius < ((1 : ℝ)/r n)/2 :=
      eventually_all.2 (fun i : F => hFar i)
    filter_upwards [hFar',hLim.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with n hn hne
    letI : Fact (0 < (1 : ℝ)/r n) := ⟨div_pos zero_lt_one (hr₀ n)⟩
    have hEq := rareOrigin_gaussian_mgf φ (W n) (hr₀ n) (hr₁ n) (hε₀ n) (hε₁ n)
      (fun i : F => x i) (fun i => (q i : ℝ)) hn strength θ
    change mgf (fun ω => ∑ i : F, (q i : ℝ)*X n ω i) (P n) (θ*L n) =
      Real.exp ((θ^2*(strength^2*‖∑ i : F, (q i : ℝ) • fN n i‖^2)/2)*L n) at hEq
    rw [hEq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hne.le
      (logCutoff_pos (hε₀ n) (hε₁ n)).le)
  obtain ⟨ρ,ω,u,hρ,hω,hu,hLimit,hB⟩ := rareHilbertProfile_of_rational_family_mgf_and_exclusions
    P L hLog hCost (sq_nonneg strength) A X f hA hI hM Bad hBad
  refine ⟨ρ,ω,u,hρ,hω,hu,fun i => ?_,hB⟩
  have hi := hLimit i
  change Tendsto (fun n => X (ρ n) (ω n) i) atTop (𝓝 ⟪rareOriginNoiseTest φ hs (x i),u⟫_ℝ) at hi
  rwa [rareOriginNoiseTest_inner] at hi

end FixedMass
