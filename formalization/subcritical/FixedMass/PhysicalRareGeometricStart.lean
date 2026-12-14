import FixedMass.RareLinearObservationClocks

/-! The retained lower endpoint is an actual post-modification
geometric prefix, and precedes every fixed nonzero limiting scale. -/

open Filter Function Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

theorem exists_physicalRareGeometric_start_end {a start stop : ℝ} (ha : 1 < a) {N : ℕ}
    (hStart : 0 ≤ start) (hOrder : start < stop)
    (hStop₀ : (N:ℝ)*Real.log a ≤ stop) (hStop₁ : stop ≤ ((N+1:ℕ):ℝ)*Real.log a) :
    ∃ ℓ n : ℕ, ℓ+n = N ∧ (ℓ:ℝ)*Real.log a ≤ start ∧ start < ((ℓ+1:ℕ):ℝ)*Real.log a ∧
      (start=0 → ℓ=0) ∧ ((ℓ+n:ℕ):ℝ)*Real.log a ≤ stop ∧ stop ≤ ((ℓ+n+1:ℕ):ℝ)*Real.log a := by
  let d := Real.log a
  let ℓ := min N ⌊start/d⌋₊
  let n := N-ℓ
  have hd : 0 < d := Real.log_pos ha
  have hℓ : ℓ ≤ N := min_le_left _ _
  have hn : ℓ+n=N := Nat.add_sub_of_le hℓ
  refine ⟨ℓ,n,hn,?_,?_,?_,?_,?_⟩
  · have h : (ℓ:ℝ) ≤ (⌊start/d⌋₊:ℝ) := by exact_mod_cast min_le_right N ⌊start/d⌋₊
    exact (le_div_iff₀ hd).mp (h.trans (Nat.floor_le (div_nonneg hStart hd.le)))
  · by_cases h : N ≤ ⌊start/d⌋₊
    · dsimp only [ℓ]
      rw [min_eq_left h]
      exact hOrder.trans_le hStop₁
    · dsimp only [ℓ]
      rw [min_eq_right (le_of_not_ge h),Nat.cast_add,Nat.cast_one]
      exact (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (start/d))
  · intro hs
    simp [ℓ,hs]
  · rwa [hn]
  · rwa [hn]

theorem eventually_physicalRare_start_lt_of_relative_limit
    {I : Type*} {l : Filter I} (L r₀ T stop : I → ℝ)
    (hL₀ : ∀ i, 0 < L i) (hr₀ : ∀ i, 0 < r₀ i)
    (hL : Tendsto L l atTop)
    (hMicro : Tendsto (fun n ↦ r₀ n/(r₀ n*Real.exp (T n))) l (𝓝 0))
    {η : ℝ} (hη : 0 < η)
    (hObs : Tendsto (fun n ↦ (r₀ n*Real.exp (stop n))/(r₀ n*Real.exp (T n))) l (𝓝 η)) :
    ∀ᶠ n in l, max 0 (T n-20*Real.log (L n)) < stop n := by
  have hStart := tendsto_physicalRare_relative_initialRadius L r₀ (fun n ↦ r₀ n*Real.exp (T n)) hL hMicro
  filter_upwards [hStart.eventually (Iio_mem_nhds (half_pos hη)),
    hObs.eventually (Ioi_mem_nhds (half_lt_self hη))] with i hB hE
  have h := hB.trans hE
  rw [← physicalRare_relative_initialClock (hL₀ i) (hr₀ i)] at h
  have h' := (div_lt_div_iff_of_pos_right (mul_pos (hr₀ i) (Real.exp_pos (T i)))).mp h
  exact Real.exp_lt_exp.mp ((mul_lt_mul_left (hr₀ i)).mp h')

theorem eventually_physicalRare_relative_start_log_bound
    {I : Type*} {l : Filter I} (L r₀ T : I → ℝ) (hL₀ : ∀ i, 0 < L i)
    (hr₀ : ∀ i, 0 < r₀ i) (hL : Tendsto L l atTop) (hT : ∀ᶠ i in l, 0 ≤ T i) :
    ∀ᶠ i in l,
      let q := (r₀ i*Real.exp (max 0 (T i-20*Real.log (L i))))/(r₀ i*Real.exp (T i))
      0 < q ∧ (L i)^(-(20:ℝ)) ≤ q ∧ q ≤ 1 ∧ 1+|Real.log q| ≤ 20*(1+Real.log (L i)) := by
  filter_upwards [hL.eventually_ge_atTop (1:ℝ),hT] with i hOne hT
  intro q
  have hq : 0 < q := div_pos (mul_pos (hr₀ i) (Real.exp_pos _)) (mul_pos (hr₀ i) (Real.exp_pos _))
  have hLog := Real.log_nonneg hOne
  have hq₁ : q ≤ 1 := (div_le_one (mul_pos (hr₀ i) (Real.exp_pos _))).2 <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (max_le hT (by linarith only [hLog]))) (hr₀ i).le
  have hLo : (L i)^(-(20:ℝ)) ≤ q := by
    dsimp only [q]
    rw [physicalRare_relative_initialClock (hL₀ i) (hr₀ i)]
    exact le_max_right _ _
  refine ⟨hq,hLo,hq₁,?_⟩
  have h := Real.log_le_log (Real.rpow_pos_of_pos (hL₀ i) _) hLo
  rw [Real.log_rpow (hL₀ i)] at h
  rw [abs_of_nonpos (Real.log_nonpos hq.le hq₁)]
  linarith only [h,hLog]

end FixedMass
