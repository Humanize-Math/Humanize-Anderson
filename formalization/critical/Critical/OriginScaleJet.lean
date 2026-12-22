import Critical.OriginSecants
import Critical.MeterSquare
import Critical.MeterNoiseChord

/-! A sequence of logarithmic scale shifts staying within the common
noise chart and carrying a uniform bound on the secant variance. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Six
open PAM4D FixedMass MeasureTheory Set Topology Filter Tangent.Origin
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
variable {φ : UnitTorusMollifier} {r : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {Z : Ω → Surface r}
local notation "μ" => (P : Measure Ω)

theorem Coupled.secants (h : Coupled φ W Z) (hr : 0 < r) (u : Range r)
    (i : Cutoff) (he : (u:ℝ) = i.ε) (hi : r < i.ε) :
    ∃ (C : ℝ) (t : ℕ → ℝ) (j : ℕ → Cutoff), (∀ n, (j n).ε = i.ε * Real.exp (-t n)) ∧
      Secants μ t (fun n => φ.sample W (j n).ε) (φ.sample W i.ε)
        (fun z => (-i.ε) • Z z (u,u)) C := by
  let ε := i.ε
  let d (n : ℕ) := 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall fun n => by
      change d n ≠ 0
      unfold d
      positivity⟩
  have hm : HasDerivAt (fun x : ℝ => ε * Real.exp (-x)) (-ε) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).neg.exp.const_mul ε)
  have ht := hm.tendsto_slope_zero.comp hd
  have ht' : Tendsto (fun n => (d n)⁻¹ • (ε*Real.exp (-(d n))-ε)) atTop (𝓝 (-ε)) := by
    simpa only [Function.comp_def,zero_add,neg_zero,Real.exp_zero,mul_one] using ht
  have h₀ : Tendsto d atTop (𝓝 0) := hd.mono_right nhdsWithin_le_nhds
  have hx : Tendsto (fun n => ε*Real.exp (-(d n))) atTop (𝓝 ε) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp h₀.neg).const_mul ε
  have hc : Chord d (fun n => ε*Real.exp (-(d n))) (fun _ => ε) ε (-ε) :=
    ⟨.of_forall (fun n => by unfold d; positivity),hx,tendsto_const_nhds,ht'⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hx.eventually (isOpen_Ioo.mem_nhds
    (show ε ∈ Ioo r (1:ℝ) from ⟨hi,i.small⟩))).and hc.bound)
  let t (n : ℕ) := d (n+N)
  let j (n : ℕ) : Cutoff :=
    ⟨ε*Real.exp (-t n),1,hr.trans (hN _ (Nat.le_add_left N n)).1.1,
      (hN _ (Nat.le_add_left N n)).1.2,zero_lt_one⟩
  let b (n : ℕ) : Range r := ⟨(j n).ε,Ioo_subset_Icc_self (hN _ (Nat.le_add_left N n)).1⟩
  have ht₀ (n : ℕ) : t n ≠ 0 := by unfold t d; positivity
  have he' : Chord t (fun n => (b n:ℝ)) (fun _ => (u:ℝ)) (u:ℝ) (-i.ε) := by
    rw [he]
    exact ⟨.of_forall ht₀,hx.comp (tendsto_add_atTop_nat N),tendsto_const_nhds,
      ht'.comp (tendsto_add_atTop_nat N)⟩
  have hv := h.chord (x := b) (y := fun _ => u) (u := u) he'
  obtain ⟨K,hK,hb⟩ := field_square φ hr W
  let U n := φ.sample W (j n).ε
  let q := quotient t U (φ.sample W i.ε)
  have hi' (n) : Integrable (fun z => ‖q n z‖^2) μ ∧
      (∫ z, ‖q n z‖^2 ∂μ) ≤ K * (‖-ε‖+1)^2 := by
    obtain ⟨h₁,h₂⟩ := hb (b n) u
    rw [he] at h₁ h₂
    change Integrable (fun z => ‖φ.sample W (j n).ε z-φ.sample W i.ε z‖^2) μ at h₁
    simp only [q,quotient,U,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    refine ⟨h₁.const_mul _,?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans ?_
    have hb' : dist (b n) u ≤ |t n| * (‖-ε‖+1) := by
      rw [Subtype.dist_eq,dist_eq_norm,he]
      exact (hN _ (Nat.le_add_left N n)).2
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hb' 2) hK)
      (sq_nonneg (t n)⁻¹)
    refine hh.trans_eq ?_
    rw [mul_pow,sq_abs]
    simp only [Real.norm_eq_abs]
    field_simp [ht₀ n]
    ring
  refine ⟨K * (‖-ε‖+1)^2,t,j,fun _ => rfl,fun n => ht₀ n,h₀.comp (tendsto_add_atTop_nat N),?_,
    fun n => (hi' n).1,fun n => (hi' n).2⟩
  filter_upwards [hv] with z hz
  have hh := hz.vel
  rw [he] at hh
  exact hh

end Critical.Shield.RollingNoise.Six
