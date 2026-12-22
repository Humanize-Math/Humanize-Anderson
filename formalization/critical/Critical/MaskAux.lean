import Critical.SeedNoise
import Critical.Window
import FixedMass.PhysicalTruncation

/-!
# The auxiliary Gaussian field of the insertion mask

Coordinate j+1 supplies the noise at layer j. The factor w² cancels
the microscopic point scale. A fixed positive threshold thus costs
a Gaussian tail at a multiple of n, uniformly over the allowed radii.
-/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

private def scaleReal (n w : ℝ) : C(ℂ, ℝ) :=
  ⟨fun z => n⁻¹*w^2*z.re, continuous_const.mul Complex.continuous_re⟩

def aux (j : ℕ) (n w : ℝ) (x : ℕ → Ω) : C(UnitTorus, ℝ) :=
  (scaleReal n w).comp (φ.sample (Seed.copy W (j+1)) w x)

theorem aux_apply (j : ℕ) (n w : ℝ) (x : ℕ → Ω) (z : UnitTorus) :
    aux φ W j n w x z = n⁻¹*w^2*(φ.sample (Seed.copy W (j+1)) w x z).re := rfl

theorem aux_measurable (j : ℕ) (n w : ℝ) :
    @Measurable _ _ _ (borel _) (aux φ W j n w) := by
  letI : MeasurableSpace C(UnitTorus, ℝ) := borel _
  letI : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
  exact (ContinuousMap.continuous_postcomp (X := UnitTorus) (scaleReal n w)).measurable.comp
    (φ.measurable_sample (Seed.copy W (j+1)) w)

private theorem gaussian (j : ℕ) {n w a D u : ℝ}
    (hn : 0 < n) (hw : 0 < w) (h₁ : w ≤ 1) (ha : 0 < a) (hD : 0 ≤ D)
    (hclear : w*(2*(φ.radius+3)) < 1)
    (hlip : ∀ z y, |φ.φ z - φ.φ y| ≤ D * dist z y)
    (hu : 1 ≤ u) (hs : 66*physicalNoiseScale φ.radius φ.bound D*u ≤ n*a) :
    (Seed.product P : Measure (ℕ → Ω)).real {x | a < ‖aux φ W j n w x‖} ≤
      (2/w)^4 * (1026*Real.exp (-(u^2))) := by
  let V := Seed.copy W (j+1)
  let ξ (z : UnitTorus) (x : ℕ → Ω) := (φ.sample V w x z).re
  have hξ (z) : ξ z =ᵐ[(Seed.product P : Measure (ℕ → Ω))]
      V.evaluate (microscopicNoiseTest hw φ.radius_nonneg φ.smooth.continuous.measurable
        φ.support φ.bounded z) := by
    filter_upwards [φ.sample_ae V hw z] with x hx
    exact congrArg Complex.re hx
  have hb := microscopicNoise_sup_tail hw h₁ φ.radius_nonneg
    ((abs_nonneg _).trans (φ.bounded 0)) hD hclear V φ.smooth.continuous.measurable
    φ.support φ.bounded hlip ξ (fun x => Complex.continuous_re.comp (φ.sample V w x).continuous)
    hξ u hu
  have hsub : {x | a < ‖aux φ W j n w x‖} ⊆
      {x | ∃ z, 66 * (physicalNoiseScale φ.radius φ.bound D/w^2)*u < |ξ z x|} := by
    intro x hx
    change a < ‖aux φ W j n w x‖ at hx
    change ∃ z, 66 * (physicalNoiseScale φ.radius φ.bound D/w^2)*u < |ξ z x|
    by_contra! h
    apply (not_le_of_gt hx)
    apply (ContinuousMap.norm_le _ ha.le).mpr
    intro z
    rw [Real.norm_eq_abs, aux_apply, abs_mul, abs_of_pos (show 0 < n⁻¹*w^2 by positivity)]
    refine (mul_le_mul_of_nonneg_left (h z) (by positivity : 0 ≤ n⁻¹*w^2)).trans ?_
    calc
      _ = 66*physicalNoiseScale φ.radius φ.bound D*u/n := by field_simp; ring
      _ ≤ a := (div_le_iff₀ hn).mpr (by linarith only [hs])
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hb)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem absorb {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℝ in atTop, ∀ n w : ℝ, N/2 ≤ n → Real.exp (-3*N) ≤ w →
      (2/w)^4 * (1026*Real.exp (-((d*n)^2))) ≤ Real.exp (-(d^2/2)*n^2) := by
  filter_upwards [eventually_ge_atTop (1029:ℝ), eventually_ge_atTop (104/d^2)]
    with N hn hn'
  intro n w h hw
  have hN : 0 < N := by linarith only [hn]
  have h₀ := (Real.exp_pos _).trans_le hw
  have he : 2/w ≤ Real.exp (1+3*N) := by
    refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (Real.exp_pos _) hw).trans ?_
    rw [neg_mul, Real.exp_neg, div_inv_eq_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  have he' : 1026 ≤ Real.exp 1025 := by linarith only [Real.add_one_le_exp 1025]
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hd)).mp hn') hN.le
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (sq_nonneg d)
  calc
    _ ≤ (Real.exp (1+3*N))^4 * (Real.exp 1025 * Real.exp (-((d*n)^2))) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      linarith only [hn,hb,hs]

theorem aux_tail_sq {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      ∀ j : ℕ, ∀ w : ℝ, Real.exp (-3*N) ≤ w → w ≤ Real.exp (-β*N) →
        (Seed.product P : Measure (ℕ → Ω)).real {x | a < ‖aux φ W j ⌊i.length⌋₊ w x‖} ≤
          Real.exp (-c*(⌊i.length⌋₊:ℝ)^2) := by
  obtain ⟨D,hD,hlip⟩ := φ.exists_lipschitz_bound
  let S := physicalNoiseScale φ.radius φ.bound D
  have hs : 0 < S := physicalNoiseScale_pos φ.radius_nonneg
    ((abs_nonneg _).trans (φ.bounded 0)) hD
  let d := a/(66*S)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d^2/2, by positivity, ?_⟩
  filter_upwards [absorb hd, eventually_ge_atTop (2:ℝ), eventually_ge_atTop (2/d),
    eventually_ge_atTop (2*(φ.radius+3)/β)] with N hu hN ht hr
  intro i hi _ j w hw hw'
  let n : ℝ := ⌊i.length⌋₊
  have hn : N/2 ≤ n := by unfold n; linarith only [Nat.lt_floor_add_one i.length, hi, hN]
  have hn' : 0 < n := by linarith only [hN, hn]
  have hwp := (Real.exp_pos _).trans_le hw
  have hw₁ : w ≤ 1 := hw'.trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (by linarith only [hN])))
  have hclear : w*(2*(φ.radius+3)) < 1 := by
    have h₁ : 2*(φ.radius+3) < Real.exp (β*N) := by
      linarith only [(div_le_iff₀ hβ).mp hr,Real.add_one_le_exp (β*N)]
    refine (mul_lt_mul_of_pos_left h₁ hwp).trans_le ?_
    rw [← le_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg, ← neg_mul]
    exact hw'
  have hlarge : 1 ≤ d*n := by
    linarith only [(div_le_iff₀ hd).mp ht, mul_le_mul_of_nonneg_left hn hd.le]
  have hscale : 66*S*(d*n) ≤ n*a := by
    rw [← mul_assoc, show 66*S*d = a from mul_div_cancel₀ _ (by positivity : 66*S ≠ 0),
      mul_comm]
  exact (gaussian φ W j hn' hwp hw₁ ha hD hclear hlip hlarge hscale).trans (hu n w hn hw)

theorem aux_tail {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (K : ℝ) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      ∀ j : ℕ, ∀ w : ℝ, Real.exp (-3*N) ≤ w → w ≤ Real.exp (-β*N) →
        (Seed.product P : Measure (ℕ → Ω)).real {x | a < ‖aux φ W j ⌊i.length⌋₊ w x‖} ≤
          Real.exp (-K*N) := by
  obtain ⟨c,hc,ht⟩ := aux_tail_sq φ W hβ ha
  filter_upwards [ht, eventually_ge_atTop (2:ℝ), eventually_ge_atTop (4*K/c)] with N h hN hK
  intro i hi hi' j w hw hw'
  refine (h i hi hi' j w hw hw').trans (Real.exp_le_exp.mpr ?_)
  have h₀ : 0 ≤ N := by linarith only [hN]
  have hn : N/2 ≤ (⌊i.length⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one i.length, hi, hN]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hK) h₀,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2) hc.le]

end Critical.Shield
