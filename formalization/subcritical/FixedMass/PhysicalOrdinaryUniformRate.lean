import FixedMass.SharpSobolev

/-! A single strict ordinary rate serves the bounded and high zoom
contradictions uniformly over the limiting variance. -/

open Set

noncomputable section
namespace FixedMass

theorem exists_physicalOrdinary_uniform_positive_rate
    {K V M κ cap dRare : ℝ} (hK : 0 < K) (hV : 0 ≤ V) (hM : 0 < M) (hκ : κ < 1)
    (hSob : 0 < Real.sqrt sobolevSq) (hCap : 0 < cap) (hRare : 0 < dRare) :
    ∃ c ∈ Ioc (0:ℝ) cap,
      (∀ v ∈ Icc (0:ℝ) V,
        Real.sqrt (2*c*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq) ∧ K*Real.sqrt (2*c*v)<1) ∧
      ∀ z ∈ Icc (0:ℝ) 1, c*z^2<dRare := by
  let a := min M ((1-κ)*Real.sqrt sobolevSq)
  have ha : 0<a := lt_min hM (mul_pos (sub_pos.mpr hκ) hSob)
  let w := min a (1/(2*K))
  have hw : 0<w := lt_min ha (by positivity)
  let c := min cap (min (dRare/2) (w^2/(2*(V+1))))
  have hc : 0<c := lt_min hCap (lt_min (half_pos hRare) (by positivity))
  refine ⟨c,⟨hc,min_le_left _ _⟩,?_,?_⟩
  · intro v hv
    have hc' : c ≤ w^2/(2*(V+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hProd : 2*c*v ≤ w^2 := by
      calc
        _ ≤ c*(2*(V+1)) := by
          have h : v ≤ V+1 := hv.2.trans (le_add_of_nonneg_right zero_le_one)
          nlinarith only [mul_le_mul_of_nonneg_left h hc.le]
        _ ≤ _ := (le_div_iff₀ (by positivity : 0<2*(V+1))).mp hc'
    have hW : Real.sqrt (2*c*v) ≤ w := (Real.sqrt_le_sqrt hProd).trans_eq (Real.sqrt_sq hw.le)
    refine ⟨hW.trans (min_le_left _ _),?_⟩
    calc
      _ ≤ K*(1/(2*K)) := mul_le_mul_of_nonneg_left (hW.trans (min_le_right _ _)) hK.le
      _ = 1/2 := by field_simp [hK.ne'] <;> ring
      _ < _ := by norm_num
  · intro z hz
    have hz' : z^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hz.1 hz.2 2
    exact (mul_le_of_le_one_right hc.le hz').trans_lt
      (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hRare))

theorem exists_physicalOrdinary_uniform_margin_rates
    {K V M κ cap dRare : ℝ} (hK : 0 < K) (hV : 0 ≤ V) (hM : 0 < M) (hκ : κ < 1)
    (hSob : 0 < Real.sqrt sobolevSq) (hCap : 0 < cap) (hRare : 0 < dRare) :
    ∃ (rate before : ℝ), 0 < rate ∧ rate < before ∧ before ≤ cap ∧
      (∀ v ∈ Icc (0:ℝ) V,
        Real.sqrt (2*(((8/7:ℝ)^2)*before)*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq) ∧
        K*Real.sqrt (2*(((8/7:ℝ)^2)*before)*v)<1) ∧
      ∀ z ∈ Icc (0:ℝ) 1, before*z^2<dRare ∧ rate*z^2<dRare/2 := by
  obtain ⟨c,hc,hVariance,hDecay⟩ :=
    exists_physicalOrdinary_uniform_positive_rate hK hV hM hκ hSob hCap hRare
  let before := (7/8:ℝ)^2*c
  have hBefore : 0 < before := mul_pos (by norm_num) hc.1
  have hLe : before ≤ c := mul_le_of_le_one_left hc.1.le (by norm_num)
  have hRescale : (8/7:ℝ)^2*before = c := by dsimp only [before]; ring
  refine ⟨before/2,before,half_pos hBefore,half_lt_self hBefore,hLe.trans hc.2,?_,?_⟩
  · intro v hv
    rw [hRescale]
    exact hVariance v hv
  · intro z hz
    have h := (mul_le_mul_of_nonneg_right hLe (sq_nonneg z)).trans_lt (hDecay z hz)
    exact ⟨h,by linarith only [h,show before/2*z^2 = (before*z^2)/2 by ring]⟩

end FixedMass
