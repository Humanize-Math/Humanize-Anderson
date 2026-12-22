import Critical.MeterPolar

/-! Two-sided comparison at moving bases. The near maximizers at
either endpoint can be transferred to one fixed Dirichlet problem. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout VaryMatrix
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {a b c : RealAxis.HeatSymbol} {A B C : Hamiltonian}
    {t δ r K ε θ : ℝ} {S : Set UnitTorus} {p : UnitTorusL2}
    {u v : UnitTorusDomain}

theorem close.exists (S : Set UnitTorus) (p : UnitTorusL2)
    (ht : 0 < t) (hd : 0 < δ) (h : Screen.Lower a (Screen.form A) t δ)
    (he : 0 < ε) : ∃ u, close a A t S p u ε := by
  obtain ⟨u,hu,hl⟩ := maximizing S p ht hd h
  obtain ⟨n,hn⟩ := (hl.eventually (lt_mem_nhds
    (show value a A t S p - ε < value a A t S p from sub_lt_self _ he))).exists
  exact ⟨u n,hu n,by linarith only [hn]⟩

private theorem relative (S : Set UnitTorus) (p : UnitTorusL2)
    (ht : 0 < t) (hd : 0 < δ) (h : Screen.Lower a (Screen.form A) t δ)
    (he : 0 ≤ ε) (hab : Above a A b B t ε) :
    value b B t S p ≤ (1+ε)*value a A t S p := by
  have hh := hab.relative ht hd he h S p
  rw [reading,reading,← mul_div_assoc,div_le_div_iff_of_pos_right ht] at hh
  exact hh

private theorem transport (ht : 0 < t) (hd : 0 < δ)
    (h : Screen.Lower a (Screen.form A) t δ)
    (hb : Screen.Lower b (Screen.form B) t δ)
    (he : 0 < ε) (he₁ : ε ≤ 1) (he₂ : ε*(6*|value a A t S p| + 3) ≤ r^2)
    (hab : Above a A b B t ε) (hba : Above b B a A t ε)
    (hu : close b B t S p u ε) :
    close a A t S p u (r^2) := by
  refine ⟨hu.1,?_⟩
  have hx : value b B t S p ≤ 2*|value a A t S p| :=
    (relative S p ht hd h he.le hab).trans (mul_le_mul
      (by linarith only [he₁] : 1+ε ≤ 2) (le_abs_self _) (le_csSup
        (bounded S p ht hd h) (zero a A t S p)) (by norm_num))
  have hg := relative S p ht hd hb he.le hba
  have hv := hu.bounded ht hd hb
  have hk := hu.2
  have hm := hab u
  unfold trial at hk ⊢
  unfold energy at hv
  linarith only [he₂,hg,hk,hm,mul_le_mul_of_nonneg_left hx he.le,
    mul_le_mul_of_nonneg_left hv he.le,mul_le_mul_of_nonneg_left he₁ he.le]

private theorem upper (v : UnitTorusDomain) (ht : 0 < t) (hd : 0 < δ)
    (h : Screen.Lower a (Screen.form A) t δ)
    (hb : Screen.Lower b (Screen.form B) t δ) (hc : Screen.Lower c (Screen.form C) t δ)
    (he : 0 < ε) (he₁ : ε ≤ 1) (he₂ : ε*(6*|value a A t S p| + 3) ≤ r^2)
    (hab : Above a A b B t ε) (hba : Above b B a A t ε)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 ≤ K) (hθ : θ ≠ 0)
    (hrate : ∀ f, |rate b B c C t θ f| ≤ K * energy a A t f)
    (hv : close a A t S p v (r^2)) :
    value b B t S p - value c C t S p + θ*rate b B c C t θ v ≤
      |θ| *((1+K*(2+4*(value a A t S p + 1)))*r) := by
  obtain ⟨u,hu⟩ := close.exists S p ht hd hb (lt_min he (mul_pos (abs_pos.mpr hθ) hr))
  have hu' := transport ht hd h hb he he₁ he₂ hab hba (u := u)
    ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
  have hp := hv.polar hu' ht hd h hr hr' hk hrate
  have ht' := (le_abs_self (θ*(rate b B c C t θ v - rate b B c C t θ u))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hp (abs_nonneg _)))
  have hh : θ*rate b B c C t θ u = trial c C t p u - trial b B t p u := by
    rw [rate,mul_div_cancel₀ _ hθ,trial,trial,sub_sub_sub_cancel_left]
  linarith only [hh,ht',hu.2.trans (min_le_right _ _),test S p ht hd hc hu.1]

theorem close.derivative (hv : close a A t S p v (r^2)) (ht : 0 < t) (hd : 0 < δ)
    (h : Screen.Lower a (Screen.form A) t δ)
    (hb : Screen.Lower b (Screen.form B) t δ) (hc : Screen.Lower c (Screen.form C) t δ)
    (he : 0 < ε) (he₁ : ε ≤ 1) (he₂ : ε*(6*|value a A t S p| + 3) ≤ r^2)
    (hab : Above a A b B t ε) (hba : Above b B a A t ε)
    (hac : Above a A c C t ε) (hca : Above c C a A t ε)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 ≤ K) (hθ : θ ≠ 0)
    (hrate : ∀ f, |rate b B c C t θ f| ≤ K * energy a A t f) :
    |(value b B t S p - value c C t S p)/θ + rate b B c C t θ v| ≤
      (1+K*(2+4*(value a A t S p + 1)))*r := by
  have hh (f : UnitTorusDomain) : rate c C b B t θ f = -rate b B c C t θ f := by
    rw [rate,rate,← neg_div,neg_sub]
  have hl := upper v ht hd h hc hb he he₁ he₂ hac hca hr hr' hk hθ
    (fun f => by rw [hh,abs_neg]; exact hrate f) hv
  rw [hh] at hl
  have hu := upper v ht hd h hb hc he he₁ he₂ hab hba hr hr' hk hθ hrate hv
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hθ)
  rw [← abs_mul,mul_add,mul_div_cancel₀ _ hθ]
  exact abs_le.mpr ⟨by linarith only [hl],hu⟩

end Critical.Shield.Local
