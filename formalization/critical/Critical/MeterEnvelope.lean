import Critical.MeterTouch

/-! Energy derivative of a compressed inverse along a moving pair,
allowing simultaneous changes of the principal symbol, the screening
correction and the bounded field. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout VaryMatrix
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {a b c : RealAxis.HeatSymbol} {A B C : Hamiltonian}
    {t δ r K ε θ : ℝ} {S : Set UnitTorus} {p : UnitTorusL2}
    {u v : UnitTorusDomain}

private theorem stationary {x y : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, ∀ᶠ n in atTop, |x n-d| ≤ ε ∧ |y n-d| ≤ ε) :
    Tendsto x atTop (𝓝 (limUnder atTop y)) := by
  have hc : CauchySeq y := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨d,hd⟩ := h (ε/3) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.1 hd
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hn' := (hN n hn).2
    rw [abs_sub_comm] at hn'
    linarith only [abs_sub_le (y m) d (y n),(hN m hm).2,hn',he]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨d,hd⟩ := h (ε/4) (by positivity)
  filter_upwards [hd,Metric.tendsto_nhds.mp hc.tendsto_limUnder _ (show 0 < ε/4 by positivity)]
    with n hn hm
  rw [Real.dist_eq] at hm ⊢
  have hn' := hn.2
  rw [abs_sub_comm] at hn'
  linarith only [he,hm,hn.1,hn',abs_sub_le (x n) d (y n),
    abs_sub_le (x n) (y n) (limUnder atTop y)]

def derivative (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t δ : ℝ) (S : Set UnitTorus)
    (p : UnitTorusL2) (Q : UnitTorusDomain → ℝ) : ℝ := by
  classical
  exact if h : 0 < t ∧ 0 < δ ∧ Screen.Lower a (Screen.form A) t δ then
    limUnder atTop (fun n => -Q ((maximizing S p h.1 h.2.1 h.2.2).choose n)) / t
  else 0

def Approximates (a : RealAxis.HeatSymbol) (A : Hamiltonian)
    (b : ℕ → RealAxis.HeatSymbol) (B : ℕ → Hamiltonian) (t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    Above a A (b n) (B n) t ε ∧ Above (b n) (B n) a A t ε

theorem derivative_limit (S : Set UnitTorus) (p : UnitTorusL2)
    (ht : 0 < t) (hd : 0 < δ) (h : Screen.Lower a (Screen.form A) t δ)
    {b c : ℕ → RealAxis.HeatSymbol} {B C : ℕ → Hamiltonian}
    {θ : ℕ → ℝ} {Q : UnitTorusDomain → ℝ}
    (hb : ∀ᶠ n in atTop, Screen.Lower (b n) (Screen.form (B n)) t δ)
    (hc : ∀ᶠ n in atTop, Screen.Lower (c n) (Screen.form (C n)) t δ)
    (h₁ : Approximates a A b B t) (h₂ : Approximates a A c C t)
    (hθ : ∀ᶠ n in atTop, θ n ≠ 0) (hk : 0 ≤ K)
    (hm : ∀ᶠ n in atTop, ∀ u, |rate (b n) (B n) (c n) (C n) t (θ n) u| ≤
      K * energy a A t u)
    (hq : ∀ u, Tendsto (fun n => rate (b n) (B n) (c n) (C n) t (θ n) u) atTop (𝓝 (Q u))) :
    Tendsto (fun n => (reading (b n) (B n) t S p - reading (c n) (C n) t S p)/θ n)
    atTop (𝓝 (derivative a A t δ S p Q)) := by
  let f := (maximizing S p ht hd h).choose
  have hf : Maximizing a A t S p f := (maximizing S p ht hd h).choose_spec
  unfold derivative
  rw [dif_pos (And.intro ht (And.intro hd h))]
  simp only [reading,← sub_div,div_right_comm _ t]
  apply Tendsto.div_const
  apply stationary
  intro ε he
  let T := 1+K*(2+4*(value a A t S p+1))
  have hp : 0 ≤ value a A t S p := le_csSup (bounded S p ht hd h) (zero a A t S p)
  have ht' : 0 < T := by unfold T; positivity
  let r := min 1 (ε/2/T)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hr₂ : T*r ≤ ε/2 := (le_div_iff₀' ht').mp (min_le_right _ _)
  let e := min 1 (r^2/(6*|value a A t S p| + 3))
  have he' : 0 < e := by unfold e; positivity
  have he₁ : e ≤ 1 := min_le_left _ _
  have he₂ : e*(6*|value a A t S p| + 3) ≤ r^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨v,hv⟩ := close.exists S p ht hd h (sq_pos_of_pos hr)
  have h₃ : ∀ᶠ n in atTop, close a A t S p (f n) (r^2) := by
    filter_upwards [hf.2.eventually (lt_mem_nhds
      (show value a A t S p - r^2 < value a A t S p from sub_lt_self _ (sq_pos_of_pos hr)))]
      with n hn
    exact ⟨hf.1 n,by linarith only [hn]⟩
  let d := fun n => rate (b n) (B n) (c n) (C n) t (θ n)
  refine ⟨-Q v,?_⟩
  filter_upwards [hb,hc,h₁ e he',h₂ e he',hθ,hm,h₃,
    Metric.tendsto_nhds.mp (hq v) (ε/2) (by positivity)]
    with n hn hn' hx hy hh hg hu hl
  constructor
  · have hl' : |d n v-Q v| ≤ ε/2 := (Real.dist_eq _ _ ▸ hl).le
    rw [sub_neg_eq_add,show ∀ x : ℝ, x + Q v = (x+d n v)-(d n v-Q v) from
      fun x => by ring]
    exact (abs_sub _ _).trans ((add_le_add
      ((hv.derivative ht hd h hn hn' he' he₁ he₂ hx.1 hx.2 hy.1 hy.2 hr hr₁ hk hh hg).trans
        hr₂) hl').trans_eq (by ring))
  · have heq : |Q (f n)-Q v| ≤ K*(2+4*(value a A t S p+1))*r :=
      le_of_tendsto ((hq (f n)).sub (hq v)).abs (hm.mono fun _ h' =>
        hu.polar hv ht hd h hr hr₁ hk h')
    change |-Q (f n) - -Q v| ≤ ε
    rw [neg_sub_neg,abs_sub_comm]
    unfold T at hr₂
    linarith only [heq,hr₂,hr,he]

end Critical.Shield.Local
