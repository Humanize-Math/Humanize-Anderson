import FixedMass.RareRayleighDilationLocalMass
import FixedMass.RareWeakLocalMass
import FixedMass.RareMorreyHeat

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareDyadicMorreyUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem rareTorusProjection4_dist_le (x y : Coordinates 4) :
    dist (torusProjection4 1 x) (torusProjection4 1 y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← torusProjection4_sub,pi_norm_le_iff_of_nonempty]
  intro i
  exact (QuotientAddGroup.norm_mk_le_norm :
    ‖((x-y) i : AddCircle (1:ℝ))‖ ≤ ‖(x-y) i‖).trans (norm_le_pi_norm (x-y) i)

set_option maxHeartbeats 3600000 in
theorem exists_rareMorrey_of_dyadic_physical_mass_uniform
    (L : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hL : Tendsto L atTop atTop)
    (v : ℕ → UnitTorusL2) (u : EuclideanRealL2) {s q M B : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hV : ∀ n, ‖v n‖ ≤ B)
    (hq₀ : 1/2 ≤ q) (hq₁ : q < 1)
    (hWeak : ∀ k : EuclideanRealL2,
      Tendsto (fun n ↦ ⟪k,@rareCenteredUnitRealification (L n) (hL₀ n) (v n)⟫_ℝ) atTop (𝓝 ⟪k,u⟫_ℝ))
    (hLocal : ∀ k, ∀ᶠ n in atTop, ∀ x : UnitTorus,
      torusLocalMass (unitGaugeCube x ((s*(1/2:ℝ)^k)/(L n)) 1) (v n) ≤ M*q^k) :
    ∃ ω C : ℝ, 0 < ω ∧ ω ≤ 1/2 ∧ 0 ≤ C ∧
      (∀ x : Coordinates 4, ∀ d > 0, (∫ y in closedBall x d, (u y)^2) ≤ C*d^(2*ω)) ∧
      ∀ d > 0, ∀ᶠ n in atTop, ∀ x : Coordinates 4,
        (∫ y in closedBall x d, (@rareCenteredUnitRealification (L n) (hL₀ n) (v n) y)^2) ≤ C*d^(2*ω) := by
  classical
  let a := (1/2:ℝ)
  let d (k : ℕ) := s*a^k/(2*Real.pi)
  let d₀ := s/(2*Real.pi)
  have ha : 0 < a := by norm_num [a]
  have ha₁ : a < 1 := by norm_num [a]
  have hq : 0 < q := ha.trans_le hq₀
  have hd₀ : 0 < d₀ := by dsimp only [d₀]; positivity
  have hd (k : ℕ) : 0 < d k := by dsimp only [d]; positivity
  have hd' (k : ℕ) : d k = d₀*a^k := by dsimp only [d,d₀]; ring
  have hda (k : ℕ) : d (k+1) = d k*a := by rw [hd',hd',pow_succ,mul_assoc]
  have hLoga := Real.log_neg ha ha₁
  have hLogq := Real.log_neg hq hq₁
  let p := Real.log q/Real.log a
  let ω := p/2
  have hp : 0 < p := div_pos_of_neg_of_neg hLogq hLoga
  have hp₁ : p ≤ 1 := by
    apply (div_le_iff_of_neg hLoga).mpr
    rw [one_mul]
    exact Real.log_le_log ha hq₀
  have hω : 0 < ω := half_pos hp
  have hω₂ : 2*ω = p := by dsimp only [ω]; ring
  have hqa : a^p = q := by
    rw [Real.rpow_def_of_pos ha]
    have he : Real.log a*p = Real.log q := by dsimp only [p]; field_simp [hLoga.ne]
    rw [he,Real.exp_log hq]
  have hdp (k : ℕ) : (d k)^p = d₀^p*q^k := by
    rw [hd',Real.mul_rpow hd₀.le (pow_nonneg ha.le _),← Real.rpow_natCast a,
      ← Real.rpow_mul ha.le,mul_comm (k:ℝ) p,Real.rpow_mul ha.le,hqa,Real.rpow_natCast]
  let w (n : ℕ) := @rareCenteredUnitRealification (L n) (hL₀ n) (v n)
  have hD (k : ℕ) : ∀ᶠ n in atTop, ∀ x : Coordinates 4,
      (∫ y in closedBall x (d k), (w n y)^2) ≤ M*q^k := by
    filter_upwards [hLocal k] with n hm
    intro x
    letI : Fact (0 < L n) := hL₀ n
    let z := torusProjection4 1 ((L n)⁻¹ • x)
    let σ := s*a^k/(L n)
    have hσ : 0 < σ := by dsimp only [σ]; exact div_pos (mul_pos hs (pow_pos ha _)) (hL₀ n).out
    let E := unitGaugeCube z σ 1
    let C := centeredFundamentalCell4 (L n)
    let G := closedBall x (d k) ∩ C
    have hC : MeasurableSet C := centeredFundamentalCell4_measurable (L n)
    have hD₀ : MeasurableSet (closedBall x (d k)) := isClosed_closedBall.measurableSet
    have hG : MeasurableSet G := hD₀.inter hC
    have hRestrict : (∫ y in closedBall x (d k), (w n y)^2) = ∫ y in G, (w n y)^2 := by
      rw [← integral_indicator hD₀,← integral_indicator hG]
      apply integral_congr_ae
      have hh := centeredTorusL2Embedding_coe (L n) ((Complex.reCLM.compLpL 2
        (volume : Measure (PAMTorus (L n)))) (rareTorusRescaling (L n) (v n)))
      filter_upwards [hh] with y hy
      change w n y = _ at hy
      by_cases h : y ∈ closedBall x (d k)
      · rw [indicator_of_mem h]
        by_cases hyC : y ∈ C
        · rw [indicator_of_mem (show y ∈ G from ⟨h,hyC⟩)]
        · rw [indicator_of_not_mem (show y ∉ G from fun he ↦ hyC he.2),hy,indicator_of_not_mem hyC]
          norm_num
      · rw [indicator_of_not_mem h,indicator_of_not_mem (show y ∉ G from fun he ↦ h he.1)]
    have hMap (y : Coordinates 4) (hyg : y ∈ G) :
        rareTorusDilation (L n) (torusProjection4 (L n) y) ∈ E := by
      have hy : y ∈ closedBall x (d k) := hyg.1
      rw [rareTorusDilation_projection]
      have hball : torusProjection4 1 ((L n)⁻¹ • y) ∈ closedBall z (σ/Real.pi) := by
        rw [mem_closedBall]
        have hh := rareTorusProjection4_dist_le ((L n)⁻¹ • y) ((L n)⁻¹ • x)
        refine hh.trans ?_
        rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hL₀ n).out.le)]
        have hy' := Metric.mem_closedBall.mp hy
        rw [dist_eq_norm] at hy'
        refine (mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr (hL₀ n).out.le)).trans ?_
        have he : (L n)⁻¹*d k = (σ/Real.pi)/2 := by dsimp only [d,σ]; ring
        rw [he]
        exact div_le_self (div_nonneg hσ.le Real.pi_pos.le) (by norm_num)
      have hG := closedBall_subset_unitGaugeCube z hσ (div_nonneg hσ.le Real.pi_pos.le) hball
      rw [show Real.pi^2*(σ/Real.pi)^2/σ^2 = 1 by field_simp [Real.pi_ne_zero,hσ.ne']] at hG
      exact hG
    rw [hRestrict]
    exact (rareCentered_rescaling_localMass_le (L n) (v n) (measurableSet_unitGaugeCube z σ 1)
      hG inter_subset_right hMap).trans (hm z)
  have hDecay : Tendsto d atTop (𝓝 0) := by
    rw [show (0:ℝ) = d₀*0 by ring]
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha₁).const_mul d₀).congr fun k ↦ (hd' k).symm
  let C := (M/(d₀^p))*(2:ℝ)^p + B^2/(d₀^p)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hB : 0 ≤ B := (norm_nonneg (v 0)).trans (hV 0)
  have hMor {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, ∀ x : Coordinates 4,
      (∫ y in closedBall x r, (w n y)^2) ≤ C*r^p := by
    have hrp : 0 < r^p := Real.rpow_pos_of_pos hr _
    have hd₀p : 0 < d₀^p := Real.rpow_pos_of_pos hd₀ _
    by_cases hrLarge : d₀ ≤ r
    · filter_upwards with n
      intro x
      have hN : ‖w n‖ ≤ B := by
        letI : Fact (0 < L n) := hL₀ n
        exact (rareCenteredUnitRealification_norm_le (L n) (v n)).trans (hV n)
      calc
        _ ≤ ‖w n‖^2 := by
          rw [← rareL2_integral_sq]
          exact setIntegral_le_integral (rareEuclideanL2_integrable_sq _) (.of_forall fun _ ↦ sq_nonneg _)
        _ ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) hN _
        _ = (B^2/(d₀^p))*(d₀^p) := (div_mul_cancel₀ _ hd₀p.ne').symm
        _ ≤ C*r^p := mul_le_mul (le_add_of_nonneg_left (by positivity))
          (Real.rpow_le_rpow hd₀.le hrLarge hp.le) hd₀p.le hC
    · have he : ∃ k, d k < r := (hDecay.eventually (Iio_mem_nhds hr)).exists
      have hPos : 0 < Nat.find he := by
        apply Nat.pos_of_ne_zero
        intro hk
        have hh := Nat.find_spec he
        rw [hk,hd',pow_zero,mul_one] at hh
        exact hrLarge hh.le
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
      have hLo : r ≤ d k := le_of_not_gt (Nat.find_min he (by omega : k < Nat.find he))
      have hHi : d k ≤ 2*r := by
        have hh := Nat.find_spec he
        rw [hk,hda] at hh
        dsimp only [a] at hh
        linarith only [hh.le]
      filter_upwards [hD k] with n hn
      intro x
      have hSmall : (d k)^p ≤ (2:ℝ)^p*r^p := by
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
        exact Real.rpow_le_rpow (hd k).le hHi hp.le
      calc
        _ ≤ ∫ y in closedBall x (d k), (w n y)^2 :=
          integral_mono_measure (Measure.restrict_mono (closedBall_subset_closedBall hLo) le_rfl)
            (.of_forall fun _ ↦ sq_nonneg _) (rareEuclideanL2_integrable_sq _).restrict
        _ ≤ M*q^k := hn x
        _ = (M/d₀^p)*(d k)^p := by rw [hdp,← mul_assoc,div_mul_cancel₀ _ hd₀p.ne']
        _ ≤ (M/(d₀^p))*((2:ℝ)^p*r^p) := mul_le_mul_of_nonneg_left hSmall (div_nonneg hM hd₀p.le)
        _ ≤ C*r^p := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hrp.le
  refine ⟨ω,C,hω,by dsimp only [ω]; linarith only [hp₁],hC,?_,?_⟩
  · intro x r hr
    rw [hω₂]
    exact rare_localMass_le_of_weak_convergence hWeak isClosed_closedBall.measurableSet
      (mul_nonneg hC (Real.rpow_nonneg hr.le _)) ((hMor hr).mono fun _ hn ↦ hn x)
  · intro r hr
    simpa only [hω₂] using hMor hr

theorem exists_rareMorrey_of_dyadic_physical_mass
    (L : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hL : Tendsto L atTop atTop)
    (v : ℕ → UnitTorusL2) (u : EuclideanRealL2) {s q M B : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hV : ∀ n, ‖v n‖ ≤ B)
    (hq₀ : 1/2 ≤ q) (hq₁ : q < 1)
    (hWeak : ∀ k : EuclideanRealL2,
      Tendsto (fun n ↦ ⟪k,@rareCenteredUnitRealification (L n) (hL₀ n) (v n)⟫_ℝ) atTop (𝓝 ⟪k,u⟫_ℝ))
    (hLocal : ∀ k, ∀ᶠ n in atTop, ∀ x : UnitTorus,
      torusLocalMass (unitGaugeCube x ((s*(1/2:ℝ)^k)/(L n)) 1) (v n) ≤ M*q^k) :
    ∃ ω C : ℝ, 0 < ω ∧ ω ≤ 1/2 ∧ 0 ≤ C ∧
      (∀ x : Coordinates 4, ∀ d > 0, (∫ y in closedBall x d, (u y)^2) ≤ C*d^(2*ω)) ∧
      ∀ x : Coordinates 4, ∀ d > 0, ∀ᶠ n in atTop,
        (∫ y in closedBall x d, (@rareCenteredUnitRealification (L n) (hL₀ n) (v n) y)^2) ≤ C*d^(2*ω) := by
  obtain ⟨ω,C,hω,hω₁,hC,hU,hV⟩ := exists_rareMorrey_of_dyadic_physical_mass_uniform
    L hL₀ hL v u hs hM hV hq₀ hq₁ hWeak hLocal
  exact ⟨ω,C,hω,hω₁,hC,hU,fun x d hd ↦ (hV d hd).mono fun _ hn ↦ hn x⟩

end FixedMass
