import Critical.ShortWeights
import Critical.ShortDefect

/-! Section 13, second term in the two-radius resolvent identity.
The perturbation vanishes on vectors supported in the inactive region.
Only the distant part of the right-hand vector needs the global bound
on the inserted potential. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 130000

private theorem truncate_away (u : UnitTorusL2) {s : Set UnitTorus} (hs : MeasurableSet s) :
    ∃ v : UnitTorusL2, (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ s → (u-v) x = 0) ∧
      ‖v‖ = Real.sqrt (∫ x in sᶜ, ‖u x‖^2 ∂(volume : Measure UnitTorus)) := by
  let v : UnitTorusL2 := ((Lp.memLp u).indicator hs.compl).toLp (sᶜ.indicator (u : UnitTorus → ℂ))
  have hv : (v : UnitTorus → ℂ) =ᵐ[volume] sᶜ.indicator (u : UnitTorus → ℂ) :=
    ((Lp.memLp u).indicator hs.compl).coeFn_toLp
  refine ⟨v,?_,?_⟩
  · filter_upwards [hv,Lp.coeFn_sub u v] with x hx he h
    rw [he,Pi.sub_apply,hx,Set.indicator_of_mem (show x ∈ sᶜ from h),sub_self]
  · have he : ‖v‖^2 = ∫ x in sᶜ, ‖u x‖^2 ∂(volume : Measure UnitTorus) := by
      rw [← complexL2_integral_norm_sq,← integral_indicator hs.compl]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
      by_cases h : x ∈ sᶜ
      · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
      · rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    rw [← he,Real.sqrt_sq (norm_nonneg _)]

/-- This numerical condition holds eventually for linearly many layers. -/
theorem eventual_change_price (A B δ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop, ∀ k : ℕ, (k:ℝ) ≤ A*N →
      (k:ℝ) + 4*B + (10*δ)⁻¹ + N ≤ c*N^2 := by
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (4*B+(10*δ)⁻¹),
    eventually_ge_atTop ((A+2)/c)] with N hN hB hA k hk
  linarith only [hk,hB,mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hA) hN]

private theorem self_le_exponential (x : ℝ) : x ≤ Real.exp x := by
  linarith only [Real.add_one_le_exp x]

private theorem change_price {N δ A t : ℝ} (hn : 1 ≤ N) (hd : 0 < δ)
    (ht : A + (10*δ)⁻¹ + N ≤ t) :
    (N^(1/50:ℝ))^2/(10*δ) * (Real.exp A * Real.exp (-t)) ≤ N^(-1/50:ℝ) := by
  have hp := zero_lt_one.trans_le hn
  have he : (N^(1/50:ℝ))^2 * N^(1/50:ℝ) ≤ Real.exp N := by
    rw [← pow_succ,← Real.rpow_mul_natCast hp.le]
    exact (Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (1/50:ℝ)*(↑(2+1:ℕ):ℝ) ≤ 1)).trans
        ((Real.rpow_one N).trans_le (self_le_exponential N))
  rw [show (-1/50:ℝ) = -(1/50) by ring,Real.rpow_neg hp.le,← one_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  calc
    _ = ((N^(1/50:ℝ))^2 * N^(1/50:ℝ)) * (10*δ)⁻¹ * (Real.exp A * Real.exp (-t)) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ Real.exp N * Real.exp ((10*δ)⁻¹) * (Real.exp A * Real.exp (-t)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul he (self_le_exponential _) (by positivity)
        (Real.exp_pos _).le) (by positivity)
    _ ≤ 1 := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
      linarith only [ht]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))
  (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z

/-- The mask kills all vectors supported on the enlarged region.
The input to the perturbation has an exponentially small exterior tail
before any of the intermediate potential increments are applied. -/
structure Changes (ω : Ω × ℝ) (T : UnitTorusOperator) (K : ℝ) where
  region : Set UnitTorus
  enlarged : Set UnitTorus
  measurable : MeasurableSet region
  measurable' : MeasurableSet enlarged
  order : y.m ≤ y'.m
  separation : ∀ i, y.m ≤ i → i < y'.m → ∀ x ∉ enlarged, ∀ u ∈ region,
    Real.sqrt (b.layers.layer i).t/10 ≤ dist x u
  inactive : ∀ i, y.m ≤ i → i < y'.m → ∀ v : UnitTorusL2,
    (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ enlarged → v x = 0) →
      (b.layers.layer i).K (fun _ => true) ω v = 0
  c : ℝ
  price : (b.layers.k:ℝ) + 4*b.layers.B + (10*b.layers.δ)⁻¹ + N ≤ c*N^2
  small : ‖T‖ ≤ K
  tail : ∀ f : UnitTorusL2,
    Real.sqrt (∫ x in regionᶜ, ‖(((d₀).W ω * (1 + y.Dstar * (d₀).K') * T) f) x‖^2
      ∂(volume : Measure UnitTorus)) ≤ Real.exp (-(c*N^2)) * ‖f‖

variable {y y' hw h₁ z} {ω : Ω × ℝ} {T : UnitTorusOperator} {K : ℝ}

theorem Changes.vanish (h : y.Changes y' hw h₁ z ω T K) (u : UnitTorusL2)
    (hu : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ h.region → u x = 0) :
    y.Ustar y' ω u = 0 := by
  obtain ⟨r,-⟩ := y.run ω
  have he (i : ℕ) (hi : y.m ≤ i) (hj : i ≤ y'.m) :
      (b.atLayer i).V ω u = y.U ω u := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have hk : i < b.layers.k := lt_of_lt_of_le hj y'.stop
      have hs := (r.truncated i hk).spread h.measurable h.measurable' (h.separation i hi hj)
      have hz := h.inactive i hi hj _ (hs.vanish u hu)
      exact (y.inactive ω i hk u hz).trans (ih (Nat.le_of_succ_le hj))
  have hz : y'.U ω u = y.U ω u := he _ h.order le_rfl
  rw [Ustar,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,hz,sub_self,smul_zero]

theorem Ustar_size (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w)) (hw : 0 < w)
    (ω : Ω × ℝ) :
    ‖y.Ustar y' ω‖ ≤ Real.exp ((b.layers.k:ℝ)+4*b.layers.B) := by
  unfold Ustar
  refine (norm_smul_le ((w^2:ℝ):ℂ) (y'.U ω - y.U ω)).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans
    (y.amplitude hw ω _ y'.stop)

theorem Changes.remote (h : y.Changes y' hw h₁ z ω T K) :
    ‖y.Ustar y' ω * ((d₀).W ω * (1 + y.Dstar * (d₀).K') * T)‖ ≤
      Real.exp ((b.layers.k:ℝ)+4*b.layers.B) * Real.exp (-(h.c*N^2)) := by
  let R := (d₀).W ω * (1 + y.Dstar * (d₀).K') * T
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  obtain ⟨v,hv,he⟩ := truncate_away (R f) h.measurable
  have hz := h.vanish _ hv
  rw [map_sub,sub_eq_zero] at hz
  change ‖y.Ustar y' ω (R f)‖ ≤ _
  rw [hz,mul_assoc]
  exact ((y.Ustar y' ω).le_opNorm v).trans
    (mul_le_mul (y.Ustar_size y' hw ω) (he.trans_le (h.tail f)) (norm_nonneg _) (Real.exp_pos _).le)

theorem Changes.bound (h : y.Changes y' hw h₁ z ω T K) :
    ‖T.adjoint * (y'.upper ω * y.Ustar y' ω * (d₀).W ω *
      (1 + y.Dstar * (d₀).K')) * T‖ ≤ K*N^(-1/50:ℝ) := by
  let R := (d₀).W ω * (1 + y.Dstar * (d₀).K') * T
  have hs := y'.upper_size hw ω
  have hp := change_price b.param.hn b.layers.aux.1 h.price
  have he : ‖y'.upper ω * (y.Ustar y' ω * R)‖ ≤ N^(-1/50:ℝ) :=
    (norm_mul_le _ _).trans ((mul_le_mul hs h.remote (norm_nonneg _)
      ((norm_nonneg _).trans hs)).trans hp)
  have ht : ‖T.adjoint‖ ≤ K := (ContinuousLinearMap.adjoint.norm_map T).trans_le h.small
  have hrew : T.adjoint * (y'.upper ω * y.Ustar y' ω * (d₀).W ω *
      (1 + y.Dstar * (d₀).K')) * T = T.adjoint * (y'.upper ω * (y.Ustar y' ω * R)) := by
    simp only [R,mul_assoc]
  rw [hrew]
  exact (norm_mul_le _ _).trans (mul_le_mul ht he (norm_nonneg _) ((norm_nonneg _).trans ht))

end Critical.ShortTest.ShortAt

