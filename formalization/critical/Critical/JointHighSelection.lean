import Critical.JointHighWeak
import Critical.AlarmSelect

/-! Selection at the moving height-dependent cost. The cost of the
exceptional tests need only be larger than the limiting point cost. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point.High

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {N z r : ℕ → ℝ} {Y : ℕ → Z → ℝ} {c v D τ t : ℝ}

structure Tests (μ : Measure Z) (N : ℕ → ℝ) (v price : ℝ) where
  X : ℕ → Z → ℕ → ℝ
  f : ℕ → EuclideanRealL2
  integrable : ∀ (s : Finset ℕ) (q : s → ℚ) n θ,
    Integrable (fun ω => Real.exp ((θ*N n) * ∑ i : s, (q i : ℝ) * X n ω i)) μ
  quadratic : ∀ (s : Finset ℕ) (q : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
    mgf (fun ω => ∑ i : s, (q i : ℝ) * X n ω i) μ (θ*N n) ≤
      Real.exp ((θ^2*(v*‖∑ i : s, (q i : ℝ) • f i‖^2)/2 + η)*N n)
  bad : ℕ → ℕ → Set Z
  negligible : ∀ k, ∃ b > price, ∀ᶠ n in atTop,
    μ (bad k n) ≤ ENNReal.ofReal (Real.exp (-b*N n))

structure Selected {price : ℝ} (a : Tests μ N v price) (ρ : ℕ → ℕ) (ω : ℕ → Z)
    (h : EuclideanRealL2) : Prop where
  mono : StrictMono ρ
  small : ‖h‖ ≤ Real.sqrt (2*price*v)
  limit : ∀ i, Tendsto (fun n => a.X (ρ n) (ω n) i) atTop (𝓝 ⟪a.f i,h⟫_ℝ)
  avoid : ∀ k, ∀ᶠ n in atTop, ω n ∉ a.bad k (ρ n)

def observation (z r : ℕ → ℝ) (Y : ℕ → Z → ℝ) (n : ℕ) :=
  {ω : Z | 3*z n/4 < (1+r n)^16*Y n ω}

theorem select (hn : Tendsto N atTop atTop) (hz : Tendsto z atTop (𝓝 t))
    (hv : 0 ≤ v) (hc : 0 < c) (a : Tests μ N v (c*t^2))
    (h : ∀ n, Real.exp (-(c*N n*(z n)^2)) < μ.real (observation z r Y n)) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Z) (f : EuclideanRealL2), Selected a ρ ω f ∧
      ∀ n, ω n ∈ observation z r Y (ρ n) := by
  have hh : ∀ b > c*t^2, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-b*N n)) ≤ μ (observation z r Y n) := by
    intro b hb
    filter_upwards [((hz.pow 2).const_mul c).eventually (gt_mem_nhds hb),
      hn.eventually_ge_atTop 0] with n he hN
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    exact (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right he.le hN] :
      -b*N n ≤ -(c*N n*(z n)^2))).trans (h n).le
  obtain ⟨ρ,ω,f,hρ,he,hf,hl,ha⟩ :=
    rareHilbertProfile_of_rational_family_mgf_and_exclusions (fun _ => μ)
      N hn (by positivity : 0 ≤ c*t^2) hv (observation z r Y) a.X a.f hh
      a.integrable a.quadratic a.bad a.negligible
  exact ⟨ρ,ω,f,⟨hρ,hf,hl,ha⟩,he⟩

def Passage (τ D : ℝ) (h : EuclideanRealL2) (r y : ℕ → ℝ) : Prop :=
  ∃ (x₀ y₀ : Coordinates 4) (p : Probe τ x₀) (q : Probe τ y₀)
    (R : Inverse), ‖R‖ ≤ D ∧ Equation h R ∧
    Tendsto r atTop (𝓝 (dist x₀ y₀)) ∧ Tendsto y atTop (𝓝 |entry p q R|)

def Reached (a : Tests μ N v (c*t^2)) (τ D : ℝ)
    (z r : ℕ → ℝ) (Y : ℕ → Z → ℝ) :=
  ∀ ρ ω f, Selected a ρ ω f → ‖f‖ ≤ 1/2*Real.sqrt sobolevSq →
    (∀ n, ω n ∈ observation z r Y (ρ n)) →
    ∃ θ : ℕ → ℕ, StrictMono θ ∧
      Passage τ D f (r ∘ ρ ∘ θ) (fun n => Y (ρ (θ n)) (ω (θ n)))

private theorem small_rate {B v : ℝ} (hB : 0 < B) (hv : 0 ≤ v) :
    ∃ k > 0, ∀ c ∈ Ioc (0:ℝ) k, ∀ t ∈ Ioc (0:ℝ) 1,
      Real.sqrt (2*(c*t^2)*v) ≤ 1/2*Real.sqrt sobolevSq ∧
      B*Real.sqrt (2*(c*t^2)*v) < 3*t/4 := by
  let M := min (Real.sqrt sobolevSq/2) (1/(2*B))
  have hs : 0 < sobolevSq := by unfold sobolevSq; positivity
  have hm : 0 < M := lt_min (by positivity) (by positivity)
  have he : B*M ≤ 1/2 := by
    rw [← le_div_iff₀' hB]
    exact (min_le_right _ _).trans_eq (by ring)
  refine ⟨M^2/(2*(1+v)),by positivity,?_⟩
  rintro c ⟨hc,hu⟩ t ⟨ht,hl⟩
  have hh := (le_div_iff₀ (by positivity)).mp hu
  have hh' : 2*c*v ≤ M^2 := by linarith only [hc,hh]
  have h₀ : Real.sqrt (2*(c*t^2)*v) ≤ M*t := by
    rw [Real.sqrt_le_iff,mul_pow]
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg t)]⟩
  constructor
  · exact h₀.trans ((mul_le_of_le_one_right hm.le hl).trans
      ((min_le_left _ _).trans_eq (by ring)))
  · refine (mul_le_mul_of_nonneg_left h₀ hB.le).trans_lt ?_
    linarith only [mul_le_mul_of_nonneg_right he ht.le,ht]

theorem no_failure (μ : Measure Z) [IsProbabilityMeasure μ]
    (hT : TalentiSharpSobolev4) (hτ : 0 < τ) (hd : 0 ≤ D)
    {b : ℝ} (hb : 0 < b) (C : ℝ) (hv : 0 ≤ v) :
    ∃ k > 0, ∀ c ∈ Ioc (0:ℝ) k, ∀ t ∈ Ioc (0:ℝ) 1, ∀ {N z r : ℕ → ℝ} {Y : ℕ → Z → ℝ},
      Tendsto N atTop atTop → Tendsto z atTop (𝓝 t) →
      (∀ᶠ n in atTop, ∀ ω, Y n ω ≤ C*Real.exp (-b*r n)) →
      (∃ a : Tests μ N v (c*t^2), Reached a τ D z r Y) →
      (∀ n, Real.exp (-(c*N n*(z n)^2)) < μ.real (observation z r Y n)) → False := by
  obtain ⟨B,hB,h⟩ := linear (C := C) hτ hb hd
  obtain ⟨k,hk,hprice⟩ := small_rate hB hv
  refine ⟨k,hk,?_⟩
  rintro c hc t ht N z r Y hn hz he ⟨a,ha⟩ hbad
  obtain ⟨ρ,ω,f,hf,hw⟩ := select hn hz hv hc.1 a hbad
  obtain ⟨h₁,h₂⟩ := hprice c hc t ht
  have hs := hf.small.trans h₁
  obtain ⟨θ,hθ,x₀,y₀,p,q,R,hR,eqn,hr,hy⟩ := ha ρ ω f hf hs hw
  have hu := (hf.mono.comp hθ).tendsto_atTop
  have hdet : |entry p q R| ≤ C*Real.exp (-b*dist x₀ y₀) := by
    refine le_of_tendsto_of_tendsto hy ((Real.continuous_exp.continuousAt.tendsto.comp (hr.const_mul (-b))).const_mul C) ?_
    filter_upwards [hu.eventually he] with n hh
    exact hh (ω (θ n))
  have hmain := h R hR f x₀ y₀ _ (eqn.response hT hτ hs p q) hdet
  have hl : 3*t/4 ≤ (1+dist x₀ y₀)^16 * |entry p q R| := by
    refine le_of_tendsto_of_tendsto (((hz.comp hu).const_mul 3).div_const 4)
      (((hr.const_add 1).pow 16).mul hy) (.of_forall fun n => ?_)
    exact le_of_lt (hw (θ n))
  exact (not_le.mpr h₂) (hl.trans (hmain.trans (mul_le_mul_of_nonneg_left hf.small hB.le)))

end Point.High
end Critical.Shield.Alarm

