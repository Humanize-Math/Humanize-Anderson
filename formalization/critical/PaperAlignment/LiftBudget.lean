import Critical.ContactStop
import Critical.StayTrial

/-! Proposition T:lift. First choose a single length threshold for all
couplings in the corridor and every section on every admitted mesh. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}

theorem point_uniform {F : ℝ → Prop} (hu : ∀ᶠ g : ℝ in 𝓝[>] 0, F g) :
    ∀ᶠ N in atTop, ∀ {L : ℝ} (p : Record.Point N L), F p.g := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp hu
  filter_upwards [eventually_gt_atTop (4*Real.pi^2/ε^2),
    eventually_gt_atTop (0:ℝ)] with N hN hn
  intro L p
  have hx : p.i.y = 2*Real.pi^2*(p.g⁻¹)^2 := p.i.reciprocal
  rw [inv_pow,← div_eq_mul_inv] at hx
  have h := (le_div_iff₀ (sq_pos_of_pos p.g_positive)).mp (p.size.lower.trans_eq hx)
  have he' := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
  have hg : p.g < ε := (sq_lt_sq₀ p.g_positive.le hε.le).mp
    (lt_of_mul_lt_mul_left (by linarith only [h,he'] : N * p.g^2 < N * ε^2) hn.le)
  exact he ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq,sub_zero,abs_of_pos p.g_positive]; exact hg),
    p.g_positive⟩

theorem point_length (p : Record.Point N L) : (p.g^2)⁻¹ ≤ N := by
  have he : p.i.y = 2*Real.pi^2 * (p.g⁻¹)^2 := p.i.reciprocal
  have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
  have hv := le_mul_of_one_le_left (sq_nonneg p.g⁻¹) hp
  rw [← inv_pow]
  linarith only [p.size.upper,hv,he]

theorem lift_threshold {f : UnitTorusL2} (hf : Trajectory.RealProbe f)
    (hk : 0 < K) (hb : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ {L : ℝ} (p : Record.Point N L)
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      (φ : UnitTorusMollifier) (y : Contact Ω β),
      Nonempty (Stopped p φ W y f K) → y.S ≤ Real.exp (-2*β*N) →
        |M P (realEntry (RecordContour.original p φ W) f) -
          M P (contactEntry y.d (p.g^(5/4:ℝ)) f)| < ε := by
  let C := 2*Real.exp (1/2)+1+auxCost f (contactBound β)
  have hc : Continuous (fun g : ℝ => C*g^(1/4:ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hz : C*(0:ℝ)^(1/4:ℝ) < ε := by
    rw [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero]
    exact hε
  have hsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, C*g^(1/4:ℝ) < ε :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hz)
  have hu : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [point_uniform (stays_budget hk hb),
    point_uniform (stay_loss f (contactBound_pos hb).le),point_uniform hsmall,
    point_uniform hu] with N h hl hu' hg
  rintro L p W φ y ⟨a⟩ hs
  obtain ⟨hn,hs',hb',ha⟩ := h p N (point_length p)
  obtain ⟨ht,hl',hy⟩ := hl p y.S y.positive (hs.trans hs')
  have h₀ := a.comparison hk hn (hg p).le
  have h₁ := y.transfer (Real.rpow_pos_of_pos p.g_positive (5/4:ℝ))
    (pow_pos p.g_positive 5).le hy ht P hf
  refine lt_of_le_of_lt ((abs_sub_le _ _ _).trans
    (add_le_add (h₀.trans (add_le_add ha hb')) (h₁.trans hl'))) ?_
  rw [← add_one_mul,← add_mul]
  exact hu' p

end Critical.Shield.Method
