import FixedMass.RareWeakOperator
import FixedMass.RareRayleighSmoothGradient
import FixedMass.RareRayleighCompactChoice

/-! Weak lower semicontinuity of the actual four-dimensional gradient
form under strong convergence of the functions. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000
set_option maxRecDepth 3000

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem rareL2_test_pairing (u : EuclideanRealL2) {f : Coordinates 4 → ℝ}
    (hf : MemLp f 2 volume) : (∫ x,u x*f x) = ⟪hf.toLp f,u⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  change u x*f x = ⟪(hf.toLp f) x,u x⟫_ℝ
  rw [hx]
  simp [RCLike.inner_apply']

theorem hasWeakGradient4_of_L2_limit_energy_bound
    (u : ℕ → EuclideanRealL2) (u₀ : EuclideanRealL2) (hU : Tendsto u atTop (𝓝 u₀))
    (du : ℕ → Fin 4 → EuclideanRealL2)
    (hGrad : ∀ n, hasWeakGradient4 (u n) (fun i => du n i))
    (b : ℕ → ℝ) (E : ℝ) (hb : Tendsto b atTop (𝓝 E))
    (hEnergy : ∀ᶠ n in atTop, ∑ i, ‖du n i‖ ^ (2 : ℕ) ≤ b n) :
    ∃ du₀ : Fin 4 → EuclideanRealL2,
      hasWeakGradient4 u₀ (fun i => du₀ i) ∧ gradientEnergy4 (fun i => du₀ i) ≤ E := by
  letI : SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  have hEventually : ∀ᶠ n in atTop, (∑ i, ‖du n i‖ ^ (2 : ℕ) ≤ b n) ∧ b n ≤ E+1 := by
    filter_upwards [hEnergy,hb.eventually (Iio_mem_nhds (lt_add_of_pos_right E zero_lt_one))] with n he hn
    exact ⟨he, hn.le⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hEventually
  let B := max (E+1) 0
  have hB : 0 ≤ B := le_max_right _ _
  let D := Real.sqrt B
  let θ₀ (n : ℕ) := n+N
  have hθ₀ : StrictMono θ₀ := fun _ _ hnm => Nat.add_lt_add_right hnm N
  have hDN (i : Fin 4) (n : ℕ) : ‖du (θ₀ n) i‖ ≤ D := by
    have hEnergy' := hN (θ₀ n) (Nat.le_add_left N n)
    have hSum : ‖du (θ₀ n) i‖ ^ (2 : ℕ) ≤ ∑ j, ‖du (θ₀ n) j‖ ^ (2 : ℕ) :=
      Finset.single_le_sum (f := fun j => ‖du (θ₀ n) j‖ ^ (2 : ℕ))
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h := (hSum.trans (hEnergy'.1.trans hEnergy'.2)).trans (le_max_left (E+1) 0)
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    change ‖du (θ₀ n) i‖^2 ≤ (Real.sqrt B)^2
    rw [Real.sq_sqrt hB]
    exact h
  obtain ⟨θ,du₀,hθ,hd⟩ := exists_weak_vector_family_subsequence_real
    (fun _ : Fin 4 => D) (fun _ => Real.sqrt_nonneg _) (fun i n => du (θ₀ n) i) hDN
  let q := θ₀ ∘ θ
  have hq : StrictMono q := hθ₀.comp hθ
  have hdu (i : Fin 4) (v : EuclideanRealL2) :
      Tendsto (fun n => ⟪v,du (q n) i⟫_ℝ) atTop (𝓝 ⟪v,du₀ i⟫_ℝ) := (hd i).2 v
  have hUq : Tendsto (fun n => u (q n)) atTop (𝓝 u₀) := hU.comp hq.tendsto_atTop
  refine ⟨du₀,?_,?_⟩
  · intro i f hf hFc
    let df (x : Coordinates 4) := fderiv ℝ f x (Pi.single i 1)
    have hF : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hFc
    have hDFc : Continuous df := ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hDF : MemLp df 2 volume :=
      hDFc.memLp_of_hasCompactSupport (hFc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1))
    rw [rareL2_test_pairing u₀ hDF,rareL2_test_pairing (du₀ i) hF]
    let F : EuclideanRealL2 := hF.toLp f
    let DF : EuclideanRealL2 := hDF.toLp df
    have hL : Tendsto (fun n => ⟪DF,u (q n)⟫_ℝ) atTop (𝓝 ⟪DF,u₀⟫_ℝ) :=
      tendsto_const_nhds.inner hUq
    have hR : Tendsto (fun n => -⟪F,du (q n) i⟫_ℝ) atTop (𝓝 (-⟪F,du₀ i⟫_ℝ)) :=
      (hdu i F).neg
    refine tendsto_nhds_unique hL (hR.congr' (.of_forall fun n => ?_))
    change -⟪hF.toLp f,du (q n) i⟫_ℝ = ⟪hDF.toLp df,u (q n)⟫_ℝ
    rw [← rareL2_test_pairing (u (q n)) hDF,← rareL2_test_pairing (du (q n) i) hF]
    exact (hGrad (q n) i f hf hFc).symm
  · have hSum : Tendsto (fun n => ∑ i, ⟪du₀ i,du (q n) i⟫_ℝ)
        atTop (𝓝 (∑ i, ‖du₀ i‖ ^ (2 : ℕ))) := by
      simpa only [real_inner_self_eq_norm_sq] using
        tendsto_finset_sum (Finset.univ : Finset (Fin 4)) (fun i _ => hdu i (du₀ i))
    have hBq : Tendsto (fun n => b (q n)) atTop (𝓝 E) := hb.comp hq.tendsto_atTop
    have hPair (n : ℕ) (i : Fin 4) : 2*⟪du₀ i,du (q n) i⟫_ℝ ≤ ‖du₀ i‖^2+‖du (q n) i‖^2 := by
      have h := sq_nonneg ‖du₀ i-du (q n) i‖
      have hSym : ⟪du (q n) i,du₀ i⟫_ℝ = ⟪du₀ i,du (q n) i⟫_ℝ := real_inner_comm _ _
      rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hSym] at h
      linarith only [h]
    have hle (n : ℕ) : 2*(∑ i, ⟪du₀ i,du (q n) i⟫_ℝ) ≤ (∑ i, ‖du₀ i‖^(2 : ℕ))+b (q n) := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hPair n i
      rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
      exact h.trans (add_le_add_left (hN (q n) (Nat.le_add_left N (θ n))).1 _)
    have hLim := le_of_tendsto_of_tendsto (hSum.const_mul 2) (hBq.const_add _)
      (.of_forall hle)
    simp only [gradientEnergy4,rareL2_integral_sq]
    linarith only [hLim]

end FixedMass
