import Critical.AlarmHeatTests
import Critical.AlarmCampaign

/-! Initial branch for the same heat tensors. Periodizing an
overlapping test can slightly increase its norm, so here we use
convergence of the squared norm rather than termwise contraction. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass Filter Function MeasureTheory ProbabilityTheory PAM4D Set Seed
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

namespace Endpoint

variable {r : ℕ → ℝ} (f g : ℕ → Endpoint) (hr : ∀ n, 0 < r n)

def diagonal (n j : ℕ) := (f j).window (hr n) n * (g j).window (hr n) n

theorem norm_limit (hPeriod : Tendsto (fun n => 1/r n) atTop atTop)
    (T : Finset ℕ) (q : T → ℚ) :
    Tendsto (fun n =>
      ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ
        (∑ j : T, (q j : ℝ) • diagonal f g hr n j)‖^2)
      atTop (𝓝 (‖∑ j : T, (q j : ℝ) • target (f j) (g j)‖^2)) := by
  refine (control f g hr T q hPeriod).1.congr' (.of_forall fun n => ?_)
  let F := ∑ j : T, (q j : ℝ) • diagonal f g hr n j
  have he (x : UnitTorus) : F x = tensor f g hr T q n (x,x) := by
    exact diagonalTensorTest_apply (fun j : T => (q j : ℝ))
      (fun j => (f j).window (hr n) n) (fun j => (g j).window (hr n) n) x
  change Kernel.datum (tensor f g hr T q n) =
    ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ F‖^2
  rw [realL2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure UnitTorus) F] with x hx
  exact congrArg (fun y : ℝ => y^2) ((he x).symm.trans hx.symm)

end Endpoint

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : ℕ → Cutoff) {m : ℕ → ℝ} {M : ℝ}

def rawHeatProjections (hl : Tendsto (fun n => (i n).length) atTop atTop)
    (hm : Tendsto m atTop (𝓝 M)) (hp : 0 < M)
    (hv : Tendsto (fun n => (i n).strength^2) atTop (𝓝 (variance M)))
    (u v : ℕ → Endpoint) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hPeriod : Tendsto (fun n => 1/r n) atTop atTop)
    (bad : ℕ → ℕ → Set (Ω × ℝ))
    (hb : ∀ k, ∃ b > rate M, ∀ᶠ n in atTop,
      (normalProduct P : Measure (Ω × ℝ)) (bad k n) ≤ ENNReal.ofReal (Real.exp (-b*(i n).length))) :
    Projections (fun _ => (normalProduct P : Measure (Ω × ℝ))) (fun n => (i n).length) m M :=
  let ψ := Endpoint.diagonal u v hr
  let f := fun j => Endpoint.target (u j) (v j)
  { length := hl
    limit := hm
    pos := hp
    X n z j := raw φ W (i n) (ψ n j) z
    f := f
    integrable s q n θ :=
      (raw_combination φ W (i n) (fun j : s => (q j : ℝ)) (fun j => ψ n j) θ).1
    quadratic := by
      intro s q θ η hη
      let D := ‖∑ j : s, (q j : ℝ) • f j‖^2
      have hc := (hv.const_mul (θ^2/2)).mul (Endpoint.norm_limit u v hr hPeriod s q)
      have he : θ^2/2*variance M*D < θ^2*(variance M*D)/2 + η := by
        linarith only [hη]
      filter_upwards [hc.eventually (gt_mem_nhds he)] with n hn'
      let F := ∑ j : s, (q j : ℝ) • ψ n j
      let X (z : Ω × ℝ) := ∑ j : s, (q j : ℝ)*raw φ W (i n) (ψ n j) z
      let μ := (normalProduct P : Measure (Ω × ℝ))
      obtain ⟨ht,ht'⟩ := raw_combination φ W (i n) (fun j : s => (q j : ℝ)) (fun j => ψ n j) θ
      have hz : 0 < mgf X μ (θ*(i n).length) := mgf_pos ht
      have hF := φ.norm_integral_smul_test_le (i n).positive F
      have hQ : Real.log (mgf X μ (θ*(i n).length))/(i n).length ≤ θ^2*(variance M*D)/2+η := by
        exact ht'.trans_le ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF 2)
          (show 0 ≤ θ^2/2*(i n).strength^2 by positivity)).trans hn'.le)
      exact (Real.log_le_iff_le_exp hz).mp ((div_le_iff₀ (i n).length_pos).mp hQ)
    bad := bad
    negligible := hb }

end Critical.Shield.Alarm

