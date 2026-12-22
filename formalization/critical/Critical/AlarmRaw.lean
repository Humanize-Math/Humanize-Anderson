import Critical.AlarmGaussian

/-! Raw-field projections on the product law. Their only normalization
requirements are deterministic L² estimates on linear combinations of
the test functions and the limiting squared strength. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter
open scoped FixedMass ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : ℕ → Cutoff) {m : ℕ → ℝ} {M : ℝ}

def rawProjections (hl : Tendsto (fun n => (i n).length) atTop atTop)
    (hm : Tendsto m atTop (𝓝 M)) (hp : 0 < M)
    (hv : Tendsto (fun n => (i n).strength^2) atTop (𝓝 (variance M)))
    (f : ℕ → EuclideanRealL2) (ψ : ℕ → ℕ → C(UnitTorus,ℝ))
    (hψ : ∀ (s : Finset ℕ) (q : s → ℚ), ∀ᶠ n in atTop,
      ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ (∑ j : s, (q j : ℝ) • ψ n j)‖ ≤
        ‖∑ j : s, (q j : ℝ) • f j‖)
    (bad : ℕ → ℕ → Set (Ω × ℝ))
    (hb : ∀ k, ∃ b > rate M, ∀ᶠ n in atTop,
      (normalProduct P : Measure (Ω × ℝ)) (bad k n) ≤ ENNReal.ofReal (Real.exp (-b*(i n).length))) :
    Projections (fun _ => (normalProduct P : Measure (Ω × ℝ))) (fun n => (i n).length) m M where
  length := hl
  limit := hm
  pos := hp
  X n z j := raw φ W (i n) (ψ n j) z
  f := f
  integrable s q n θ :=
    (raw_combination φ W (i n) (fun j : s => (q j : ℝ)) (fun j => ψ n j) θ).1
  quadratic := by
    intro s q θ η hη
    let D := ‖∑ j : s, (q j : ℝ) • f j‖^2
    have hc := (hv.const_mul (θ^2/2)).mul_const D
    have he : θ^2/2*variance M*D < θ^2*(variance M*D)/2 + η := by
      linarith only [hη]
    filter_upwards [hψ s q,hc.eventually (gt_mem_nhds he)] with n hn hn'
    let F := ∑ j : s, (q j : ℝ) • ψ n j
    let X (z : Ω × ℝ) := ∑ j : s, (q j : ℝ)*raw φ W (i n) (ψ n j) z
    let μ := (normalProduct P : Measure (Ω × ℝ))
    obtain ⟨ht,ht'⟩ := raw_combination φ W (i n) (fun j : s => (q j : ℝ)) (fun j => ψ n j) θ
    have hz : 0 < mgf X μ (θ*(i n).length) := mgf_pos ht
    have hF := (φ.norm_integral_smul_test_le (i n).positive F).trans hn
    have hQ : Real.log (mgf X μ (θ*(i n).length))/(i n).length ≤ θ^2*(variance M*D)/2+η := by
      exact ht'.trans_le ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF 2)
        (show 0 ≤ θ^2/2*(i n).strength^2 by positivity)).trans hn'.le)
    exact (Real.log_le_iff_le_exp hz).mp ((div_le_iff₀ (i n).length_pos).mp hQ)
  bad := bad
  negligible := hb

end Critical.Shield.Alarm

