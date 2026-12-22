import PaperAlignment.SingleWaveNormalize

/-! Part II, §19. Uniform first absolute moments at all retained Fourier
waves. The rate and threshold precede the choice of a mesh or sample. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveAbsoluteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000


open Waves Shield Shield.Method Shield.Reset Trajectory.FirstContact
open RealAxis RealAxis.HeatSymbol
variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i j : ℕ}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β}
  {K : Space Ω → Fourier}
  (x : WaveControl r i (normalProduct (Seed.product P)) K y.b.A)
  (v : Reference y)


local notation "E" => torusOperatorMode 1
local notation "D" => (s.data i)


private theorem scaling {F G B H : Space Ω → ℝ} {a b d t : ℝ} (m : Measure (Space Ω))
    (h : ∀ ω, F ω - G ω = a*(B ω-H ω))
    (ha : 0 ≤ a) (hc : 0 ≤ b) (hb : a ≤ b*d)
    (hz : d*err m B H ≤ t) : err m F G ≤ b*t := by
  unfold err
  simp_rw [h,abs_mul,abs_of_nonneg ha,integral_const_mul]
  exact (mul_le_mul_of_nonneg_right hb (integral_nonneg (fun _ => abs_nonneg _))).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hz hc))

include x in
theorem absolute (h : Prescribed s j i) (hv : v.G = 1)
    (ht : Real.exp (-y.s) = s.d i) (hm : Measurable K)
    (hp : Parameters D s.budget.n s.budget.H s.budget.b s.budget.β s.budget.ι (scale i))
    (hs : (s.d i)^2 ≤ 1/2) (k : Grid 4) (hw : y.S*(3/2*frequency k) ≤ 1/8) :
    let T := (r.returnCoeff + 2*r.pairCoeff) * Real.exp (-r.margin*scale i)
    err (supply P) (offDiag j i k ∘ K) (v.offAt k) ≤ 8*Real.exp 1*T ∧
    err (supply P) (diag j i k ∘ K) (v.measureAt 1 k) ≤ 4*Real.exp 1*T := by
  have hy : y.S = (s.d i)^2 := congrArg (·^2) ht
  rw [hy] at hw
  obtain ⟨ha,hb,hc⟩ := charge s i k hs hw
  have h₀ : 0 < Waves.heat (s.d i) 0 :=
    cutoffGreenSymbol_pos (sq_pos_of_pos (s.hd i)) (massiveFrequency_pos zero_lt_one 0)
  exact ⟨scaling _ (x.off_identity v h hv ht k) (by positivity) (by positivity) hc
      (x.accuracy (pair_off k) hm hp),
    scaling _ (x.diag_identity v h hv ht k) (by positivity) (by positivity) hb
      (x.accuracy (pair_diag k) hm hp)⟩

private theorem shrink {t : ℝ} (ht : 0 < t) (b : ℝ) (n : ℕ) :
    ∀ᶠ i in atTop, b*Real.exp (-t*scale i) ≤ 1/(scale i)^n := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) t ht).comp scale_tendsto
  have hh := h.const_mul b
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with i hi
  change b*((scale i)^(n:ℝ)*Real.exp (-t*scale i)) < 1 at hi
  rw [Real.rpow_natCast] at hi
  rw [le_div_iff₀ (pow_pos (scale_pos i) n)]
  rw [mul_assoc,mul_comm (Real.exp _)]
  exact hi.le

theorem uniform (r : Rates s.budget) :
    ∀ᶠ i in atTop, ∀ {j : ℕ}, Prescribed s j i →
    ∀ {y : Contact (Space Ω) β} {K : Space Ω → Fourier},
      Nonempty (WaveControl r i (normalProduct (Seed.product P)) K y.b.A) →
      ∀ v : Reference y, v.G = 1 → Real.exp (-y.s) = s.d i → Measurable K →
      ∀ k : Grid 4, y.S*(3/2*frequency k) ≤ 1/8 →
        err (supply P) (offDiag j i k ∘ K) (v.offAt k) ≤ 1/(scale i)^5 ∧
        err (supply P) (diag j i k ∘ K) (v.measureAt 1 k) ≤ 1/(scale i)^2 := by
  let C := r.returnCoeff + 2*r.pairCoeff
  have hβ : 0 < 2*s.β := mul_pos (by norm_num) (s.positive.trans s.damping)
  have ht := shrink hβ 2 0
  filter_upwards [ht,s.budget.physical,shrink r.margin_pos (8*Real.exp 1*C) 5,
    shrink r.margin_pos (4*Real.exp 1*C) 2] with i hi hp h₅ h₂ j h y K hx v hv he hm k hk
  have hs : (s.d i)^2 ≤ 1/2 := by
    rw [s.cap_eq,neg_mul (2:ℝ) s.β]
    rw [pow_zero,div_one] at hi
    linarith
  obtain ⟨ho,hd⟩ := hx.some.absolute v h hv he hm hp hs k hk
  rw [mul_assoc (8*Real.exp 1)] at h₅
  rw [mul_assoc (4*Real.exp 1)] at h₂
  exact ⟨ho.trans h₅,hd.trans h₂⟩

end Critical.Readout.WaveControl
