import Critical.Clip
import Critical.TerminalRates
import Critical.Resampling

/-! Recorded points run at a prescribed length N, with no critical
asymptotic relation assumed for their coupling. A factor-two corridor
for y suffices. -/
noncomputable section
namespace Critical.Record
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

structure Corridor (N : ℝ) (i : Cutoff) : Prop where
  length : i.length = N
  lower : N/2 ≤ i.y
  upper : i.y ≤ 2*N

variable {N : ℝ} {i : Cutoff}

theorem Corridor.strength (h : Corridor N i) : i.strength ≤ 2*Real.pi := by
  have hy : i.length / 2 ≤ i.y := h.length.symm ▸ h.lower
  unfold Cutoff.y at hy
  have hs := (le_div_iff₀ (pow_pos i.coupling_pos 2)).mp hy
  apply (sq_le_sq₀ i.coupling_pos.le (by positivity : 0 ≤ 2 * Real.pi)).mp
  apply le_of_mul_le_mul_left _ i.length_pos
  linarith

theorem coupling_rates {β : ℝ} (hb : 0 < β) :
    ∀ᶠ N : ℝ in atTop, ∀ i, Corridor N i →
      0 < coupling i.strength i.ε ∧ coupling i.strength i.ε ≤ 1 ∧
        (coupling i.strength i.ε)⁻¹ ≤ Real.exp (β*N) := by
  filter_upwards [eventually_ge_atTop (4*Real.pi^2),eventually_ge_atTop (2/β^2)]
    with N hn hn'
  intro i hi
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he : i.y = 2*Real.pi^2 * (g⁻¹)^2 := i.reciprocal
  refine ⟨hg,?_,?_⟩
  · have h : (1:ℝ)^2 ≤ (g⁻¹)^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*Real.pi^2 by positivity)
      linarith only [hn,hi.lower,he]
    exact (one_le_inv₀ hg).mp (le_of_sq_le_sq h (inv_nonneg.mpr hg.le))
  · have hp : 1 ≤ 2*Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
    have hn0 : 0 < N := by rw [← hi.length]; exact i.length_pos
    have hu : (g⁻¹)^2 ≤ 2*N :=
      (le_mul_of_one_le_left (sq_nonneg _) hp).trans (he.symm.trans_le hi.upper)
    have h₅ : 2*N ≤ (β*N)^2 := by
      rw [mul_pow,sq N,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hb)).mp hn') hn0.le
    exact (le_of_sq_le_sq (hu.trans h₅) (mul_pos hb hn0).le).trans
      (by linarith only [Real.add_one_le_exp (β*N)])

theorem mass_limit (L : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ c : ℝ, |c| ≤ L * Real.exp (2*N) →
      |c-1| ≤ Real.exp (6*N)/16 := by
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (4*(L+1))] with N hn hn'
  intro c hc
  have h₂ : 1 ≤ Real.exp (2*N) := Real.one_le_exp_iff.mpr (by positivity)
  have h₄ : 16*(L+1) ≤ Real.exp (4*N) := by linarith only [Real.add_one_le_exp (4*N),hn']
  refine (abs_sub _ _).trans ?_
  rw [abs_one,show 6*N = 4*N + 2*N by ring,Real.exp_add]
  linarith only [h₂,hc,mul_le_mul_of_nonneg_right h₄ (Real.exp_pos (2*N)).le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem clip_rate {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℝ in atTop, ∀ i, Corridor N i →
      (normalProduct P : Measure (Ω × ℝ)).real {x | Real.exp (6*N)/16 <
        ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (Resampling.field φ W i x)‖} ≤
          Real.exp (-a*N) := by
  obtain ⟨B,hB,ht⟩ := φ.truncation_error W (show 0 < 2*Real.pi by positivity) ha
  have he : Tendsto (fun N : ℝ => Real.exp (-N)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,
      Eventually.of_forall fun _ => Real.exp_pos _⟩
  filter_upwards [he.eventually ht,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (16*B)),eventually_ge_atTop (0:ℝ)] with N h h₁ hn
  intro i hi
  have he' : Real.exp N = 1 / i.ε := by
    rw [← hi.length]; exact Real.exp_log (one_div_pos.mpr i.positive)
  have heps : Real.exp (-N) = i.ε := by rw [Real.exp_neg,he',one_div,inv_inv]
  rw [heps] at h
  have hb : B / i.ε ^ 2 ≤ Real.exp (6*N)/16 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    calc
      _ = 16*B * Real.exp N ^ 2 := by rw [he', div_pow, one_pow]; ring
      _ ≤ Real.exp N * Real.exp N ^ 2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
      _ ≤ Real.exp (6*N) := by rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]; linarith
  rw [Resampling.tail]
  rw [← hi.length]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ((measure_mono ?_).trans h)
  intro ω hω hne
  rw [hi.length] at hω
  exact (not_le_of_gt hω) ((norm_le_of_unclipped φ W i ω hB hi.strength hne).trans hb)

end Critical.Record
