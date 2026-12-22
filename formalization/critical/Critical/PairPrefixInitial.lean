import Critical.PairPrefixSeed

/-! The two-slot comparison keeps the Gaussian part, so only the
difference between the covariances must carry an extra coupling. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance pairPrefixInitialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

open Force

theorem shifted_seed_price {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {A r g : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hr : 0 < r) (hg : 0 < g) (hu : g ≤ 1) (hn : 2 ≤ n)
    (X Y : Fin n → Z → ℂ) (a : Fin n → ℂ) (hx : ∀ i, Measurable (X i))
    (hy : ∀ i, Measurable (Y i)) (hx' : ∀ i, MemLp (X i) n μ)
    (hb : ∀ i, eLpNorm (Y i) n μ ≤ ENNReal.ofReal (A*r⁻¹^6*g))
    (he : ∀ i, eLpNorm (fun z => X i z-a i-Y i z) n μ ≤ ENNReal.ofReal (D*r⁻¹^6*g^2)) :
    ‖uvOrderedCumulant μ X-uvOrderedCumulant μ Y‖ ≤ seedPrice n A D*g^(n+1)/r^(6*n) := by
  have hd : D*r⁻¹^6*g^2 ≤ (A+D)*r⁻¹^6*g :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))
      (by rw [sq]; exact mul_le_of_le_one_right hg.le hu) (sq_nonneg _) (by positivity)
  have hc : A*r⁻¹^6*g ≤ (A+D)*r⁻¹^6*g :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD) (by positivity)) hg.le
  have h := norm_uvOrderedCumulant_sub_le_of_shifted_slotLpError (P := μ) X Y a
    (by rw [Fintype.card_fin]; omega) hx hy (by simpa only [Fintype.card_fin] using hx')
    (by positivity) hd (fun i => by rw [Fintype.card_fin]; exact (hb i).trans (ENNReal.ofReal_le_ofReal hc))
    (by simpa only [Fintype.card_fin] using he)
  rw [Fintype.card_fin] at h
  refine h.trans_eq ?_
  unfold seedPrice
  suffices hh : ∀ a b : Fintype (Fin n → Bool),
      (@Fintype.card (Fin n → Bool) a : ℝ) *
        (cumulantWeightSum (Fin n)*(D*r⁻¹^6*g^2*((A+D)*r⁻¹^6*g)^(n-1))) =
      (@Fintype.card (Fin n → Bool) b : ℝ) *
        (cumulantWeightSum (Fin n)*(D*(A+D)^(n-1)))*g^(n+1)/r^(6*n) by
    exact hh _ _
  intro a b
  rw [Subsingleton.elim a b]
  rw [mul_pow,mul_pow,← pow_mul,div_eq_mul_inv,← inv_pow,
    show g^(n+1) = g^2*g^(n-1) by rw [← pow_add]; congr 1; omega,
    show r⁻¹^(6*n) = r⁻¹^6*r⁻¹^(6*(n-1)) by rw [← pow_add]; congr 1; omega]
  ring!


theorem start_error (φ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ)
    {α : ℝ} (hα : 0 < α) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope)
      {L c : ℝ}, v.p.Born W φ L B c →
      let i := v.p.i
      let g := coupling i.strength i.ε
      let r := Real.exp (start v)
      let ht := mul_pos hα (sq_pos_of_pos (Real.exp_pos (start v)))
      i.ε * (2*(φ.radius+3)) < 1 → 2*Real.pi*r ≤ 1 → 2*(α*r^2) ≤ 1 →
      g ≤ 1 → |c-1| < J*g^2/i.ε^2 → ∀ z : Ends (Fin 2),
      ‖uvOrderedCumulant (supply P) (fun j => startEntry ht v (z (j,false),z (j,true))) -
        rawPair (Seed.copy W 0) φ i ht z‖ ≤ C*g^3/r^(6*2:ℕ) := by
  have hn' : 0 < (2:ℕ) := by decide
  obtain ⟨A,hA,hg⟩ := raw_bound φ hα 2
  obtain ⟨D,hD,hd⟩ := clip_bound φ hB hα hn'
  obtain ⟨Q,hQ,hq⟩ := quad_bound φ m J hα hn'
  refine ⟨_,seedPrice_nonneg (n := 2) hA (add_nonneg hQ hD),?_⟩
  intro Ω _ P W s v L c hc i g r ht hclear hπ ht' hg' hm z
  let u := fun j => (z (j,false),z (j,true))
  have hr : 0 < r := Real.exp_pos _
  have hp : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he := (start_small hc).1
  let W₀ := Seed.copy W 0
  let Y (j) := rawEntry i ht (u j) ∘ Resampling.field φ W₀ i
  refine shifted_seed_price hA (add_nonneg hQ hD) hr hp hg' (le_refl 2) (fun j => startEntry ht v (u j)) Y
    (fun j => drift c (α*r^2) (u j)) (fun _ => start_meas hc.origin _ _)
    (fun j => (raw_meas i ht (u j)).comp (Resampling.field_measurable φ W₀ i))
    (fun _ => start_mem hc.origin _ _)
    (fun j => hg W₀ i hr (by linarith only [ht']) (u j)) ?_
  intro j
  have h₁ := hq W v hc hclear hπ ht' hg' hm (u j)
  have h₂ := hd W₀ i hclear hr he ht' (u j)
  rw [add_mul,add_mul]
  exact slot_error hc ht (u j) (by positivity) (by positivity) hn' h₁ h₂

end Critical.Shield.Alarm.OffBall.Source.Boot


