import PaperAlignment.ShapeMasksTests
import PaperAlignment.ShapeAlarmMass

/-! Block statistics using the actual accumulated clock costs.
The costs need only vanish after rescaling, with no prescribed rate. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Method.PointCut.Look (OnSegment)
open scoped ENNReal ContinuousMap
open scoped FixedMass InnerProductSpace Topology
local instance masksStatistics : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {α : ℝ} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope} {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {M J : ℝ}
variable {step : ∀ n, (b n).Retained}

theorem Signs.vary_shifted (d : Signs b M step) (hr : ∀ n, (b n).p.Origin W (χ n) L B)
    (hm : MovingProbes m) (n : ℕ) : IdentDistrib (d.X n) (d.siteX n)
      (law P : Measure (Space Ω)) (law P : Measure (Space Ω)) := by
  let d' := step n
  exact joint_center ((hr n).entries hm d'.k (d'.prior.trans_lt (b n).inside)
    (mul_pos (Real.rpow_pos_of_pos (b n).p.i.length_pos _) (b n).radius_pos) d'.start d'.next.le
      d'.stage (b n).time (b n).site.z (d.F n) (d.G n))


namespace Signs
variable (d : Signs b M step)

theorem vary_sums_mass (hχ : OnSegment χ φ ψ) (hr : ∀ n, (b n).p.Origin W (χ n) L B)
    (hp : MovingProbes m) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hM : 0 < M) (hc₀ : MassData step)
    (T : Finset ℕ) (r : T → ℚ) :
    Nonempty (Screened (fun _ => (law P : Measure (Space Ω)))
      (fun n z => ∑ i : T, (r i : ℝ) * d.X n z i) (length b) (variance M)
      (‖∑ i : T, (r i : ℝ) • d.f₀ i‖^2)) := by
  obtain ⟨α,hα,hα'⟩ := d.limit
  have he : ∀ᶠ n in atTop, d.α n ∈ Set.Icc (α/2) (2*α) :=
    hα'.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨C,hC,h⟩ := segment_patches W φ ψ m L B hα
  let ht n := mul_pos (d.pos n) (b n).positive
  have hd : DiagonalTail (α/2) (2*α) := diagonal_tail (half_pos hα) (2*α)
  obtain ⟨H,hH,hD⟩ := Visit.Retained.vary_uniform step hχ hr hp hl d.pos hα hα' hd
  have hU (n : ℕ) := (hr n).bounded _ ((step n).prior.trans (b n).inside.le)
  have hc : ∀ᶠ n in atTop, (b n).p.Covered P (d.pos n) C := by
    filter_upwards [hl.eventually h,he] with n hn hen
    obtain ⟨t,ht,he⟩ := hχ n
    have hr' := hr n
    rw [he] at hr'
    suffices ∀ p : Course (Space Ω) m,
        p.Origin W (TwoLoop.Return.FinitePart.segment φ ψ t ht) L B → length b n = p.i.length →
        p.Covered P (d.pos n) C from this _ hr' rfl
    rintro p ⟨N,i,c,x,G,hG,hs,r,fit,start,hd,hm,_,rfl⟩ hi
    exact hn ht (x := x) hG hs r fit start hd hm hi (d.pos n) hen
  have hz : ∀ᵐ z ∂(law P : Measure (Space Ω)), True := .of_forall fun _ => trivial
  obtain ⟨z,_⟩ := hz.exists
  have ha := Visit.Retained.vary_mass step hr hl hm hM hc₀
  let U (n : ℕ) := q.setup.potential/micro L B (b n).p.i
  have hpos (n : ℕ) : 0 ≤ U n := (norm_nonneg _).trans (hU n z)
  have hu : ∀ n, ∃ E : ℝ, ∀ z, ‖(step n).effective z‖ ≤ E :=
    fun n => ⟨_,fun w => (step n).effective_norm (hpos n) w (hU n w)⟩
  have hper := Visit.period hl (fun n => (hr n).high)
  obtain ⟨htest,A,hA,hCtrl⟩ := Endpoint.control d.f d.g (fun n => (b n).radius_pos) T r hper
  let ψ (n : ℕ) := physicalCoarseTensorTest (fun i : T => (r i : ℝ))
    (fun i => (d.f i).window (b n).radius_pos n) (fun i => (d.g i).window (b n).radius_pos n)
  let a : WideData (law P : Measure (Space Ω)) (fun n => (step n).effective)
      (length b) ψ (variance M) (‖∑ i : T, (r i : ℝ) • d.f₀ i‖^2) :=
    ⟨fun n => d.α n*(b n).cut,ht,fun n => Classical.choice
      ((step n).physical_kernel (hr n) hp (ht n)),fun n => (b n).radius,
      fun n => (b n).radius_pos,A,H,⟨hA,hH⟩,ha,htest,hCtrl.mono (fun _ hv => hv.2.2),hD⟩
  have ht' : Nonempty (WideTiles a) := by
    refine ⟨⟨φ,C,A,⟨hC,hA⟩,?_,hCtrl.mono (fun _ hv => hv.2.1),
      hCtrl.mono (fun _ hv => hv.1),?_⟩⟩
    · exact (hper.eventually_ge_atTop (1:ℝ)).mono fun n hn =>
        (one_le_div (b n).radius_pos).mp hn
    · exact hc.mono fun n hn => (step n).patches hn (ψ n)
  have heq : (fun n z => ∑ i : T, (r i : ℝ)*d.X n z i) = a.value := by
    funext n
    exact (step n).tensor (hpos n) (.of_forall (hU n)) (ht n)
      (fun i : T => (r i : ℝ))
      (fun i => (d.f i).window (b n).radius_pos n) (fun i => (d.g i).window (b n).radius_pos n)
  rw [heq]
  exact (Classical.choice ht').screened hl hu

def vary_statistics_mass (hχ : OnSegment χ φ ψ) (hr : ∀ n, (b n).p.Origin W (χ n) L B)
    (hp : MovingProbes m) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hM : 0 < M) (hc : MassData step) :
    Statistics (fun _ => (law P : Measure (Space Ω))) (observations b) M :=
  screenedProjections (μ := fun _ => (law P : Measure (Space Ω))) hl hm hM d.f₀ d.X
    (fun T r => Classical.choice (d.vary_sums_mass hχ hr hp hl hm hM hc T r)) d.bad d.negligible

end Signs
section RawFields
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (χ : ℕ → UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : ℕ → Cutoff) {m : ℕ → ℝ} {M : ℝ}

def vary_rawProjections (hl : Tendsto (fun n => (i n).length) atTop atTop)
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
  X n z j := raw (χ n) W (i n) (ψ n j) z
  f := f
  integrable s q n θ :=
    (raw_combination (χ n) W (i n) (fun j : s => (q j : ℝ)) (fun j => ψ n j) θ).1
  quadratic := by
    intro s q θ η hη
    let D := ‖∑ j : s, (q j : ℝ) • f j‖^2
    have hc := (hv.const_mul (θ^2/2)).mul_const D
    have he : θ^2/2*variance M*D < θ^2*(variance M*D)/2 + η := by
      linarith only [hη]
    filter_upwards [hψ s q,hc.eventually (gt_mem_nhds he)] with n hn hn'
    let F := ∑ j : s, (q j : ℝ) • ψ n j
    let X (z : Ω × ℝ) := ∑ j : s, (q j : ℝ)*raw (χ n) W (i n) (ψ n j) z
    let μ := (normalProduct P : Measure (Ω × ℝ))
    obtain ⟨ht,ht'⟩ := raw_combination (χ n) W (i n) (fun j : s => (q j : ℝ)) (fun j => ψ n j) θ
    have hz : 0 < mgf X μ (θ*(i n).length) := mgf_pos ht
    have hF := ((χ n).norm_integral_smul_test_le (i n).positive F).trans hn
    have hQ : Real.log (mgf X μ (θ*(i n).length))/(i n).length ≤ θ^2*(variance M*D)/2+η := by
      exact ht'.trans_le ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF 2)
        (show 0 ≤ θ^2/2*(i n).strength^2 by positivity)).trans hn'.le)
    exact (Real.log_le_iff_le_exp hz).mp ((div_le_iff₀ (i n).length_pos).mp hQ)
  bad := bad
  negligible := hb


def vary_rawHeatProjections (hl : Tendsto (fun n => (i n).length) atTop atTop)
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
    X n z j := raw (χ n) W (i n) (ψ n j) z
    f := f
    integrable s q n θ :=
      (raw_combination (χ n) W (i n) (fun j : s => (q j : ℝ)) (fun j => ψ n j) θ).1
    quadratic := by
      intro s q θ η hη
      let D := ‖∑ j : s, (q j : ℝ) • f j‖^2
      have hc := (hv.const_mul (θ^2/2)).mul (Endpoint.norm_limit u v hr hPeriod s q)
      have he : θ^2/2*variance M*D < θ^2*(variance M*D)/2 + η := by
        linarith only [hη]
      filter_upwards [hc.eventually (gt_mem_nhds he)] with n hn'
      let F := ∑ j : s, (q j : ℝ) • ψ n j
      let X (z : Ω × ℝ) := ∑ j : s, (q j : ℝ)*raw (χ n) W (i n) (ψ n j) z
      let μ := (normalProduct P : Measure (Ω × ℝ))
      obtain ⟨ht,ht'⟩ := raw_combination (χ n) W (i n) (fun j : s => (q j : ℝ)) (fun j => ψ n j) θ
      have hz : 0 < mgf X μ (θ*(i n).length) := mgf_pos ht
      have hF := (χ n).norm_integral_smul_test_le (i n).positive F
      have hQ : Real.log (mgf X μ (θ*(i n).length))/(i n).length ≤ θ^2*(variance M*D)/2+η := by
        exact ht'.trans_le ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF 2)
          (show 0 ≤ θ^2/2*(i n).strength^2 by positivity)).trans hn'.le)
      exact (Real.log_le_iff_le_exp hz).mp ((div_le_iff₀ (i n).length_pos).mp hQ)
    bad := bad
    negligible := hb }


end RawFields
end Critical.Shield.Alarm
