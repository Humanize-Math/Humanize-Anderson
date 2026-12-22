import Critical.AlarmFluxCentered

/-! Conversion from the scaled price at the stamp to vanishing
charges on the countable tests. The deterministic mean and the
centered estimate are used separately. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {f z₁ c M α D u J : ℝ}

theorem relative_limit (t : Timing v) :
    Tendsto (fun p : ℕ × ℕ => (v p.2).relative (p.1+1)) rareIteratedLimit (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · refine tendsto_rareIteratedLimit_of_fixed_limits (b := fun j => Real.sqrt (t.τ (j+1)))
      (fun j => (t.converge (j+1)).sqrt) ?_
    have ht := tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < 1+q.setup.g from lt_add_of_pos_right _ q.setup.ratio)
    have hh := (ht.inv_tendsto_atTop.const_mul t.delay).sqrt
    simpa only [Timing.τ,div_eq_mul_inv,mul_zero,Real.sqrt_zero] using hh
  · exact .of_forall fun p => Real.sqrt_pos.mpr
      (div_pos ((v p.2).stamp_pos _) ((v p.2).p.r.pos _))

theorem cost_limit (t : Timing v) (D : ℝ) (k : RareWeakPDETest) :
    Tendsto (fun p : ℕ × ℕ => cost D ((v p.2).relative (p.1+1)) k) rareIteratedLimit (𝓝 0) := by
  have hr := relative_limit t
  have hl := (tendsto_mul_nonlinear_small_log_power 4).comp hr
  have hh := (((tendsto_nhdsWithin_iff.mp hr).1.mul hl).const_mul D).mul_const (unitSize k)
  rw [zero_mul,mul_zero,zero_mul] at hh
  refine hh.congr' (.of_forall fun p => ?_)
  simp only [Function.comp_apply,cost]
  ring

theorem tolerances {X : ℕ × ℕ → ℝ} (h : Tendsto X rareIteratedLimit (𝓝 0)) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop, X (j,n) ≤ E j := by
  classical
  let ε (l : ℕ) := (1:ℝ)/(l+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Q (j l : ℕ) := ∀ᶠ n in atTop, X (j,n) ≤ ε l
  have hq (l : ℕ) : ∀ᶠ j in atTop, Q j l := by
    filter_upwards [rareIteratedLimit_tendsto_iff.mp h (ε l) (by unfold ε; positivity)] with j hj
    filter_upwards [hj] with n hn
    rw [Real.dist_eq,sub_zero] at hn
    exact (le_abs_self _).trans hn.le
  let r (j : ℕ) := Nat.findGreatest (Q j) j
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop.mpr fun l => ?_
    filter_upwards [hq l,eventually_ge_atTop l] with j hj hl
    exact Nat.le_findGreatest hl hj
  refine ⟨ε ∘ r,he.comp hr,?_⟩
  filter_upwards [hq 0] with j hj
  exact Nat.findGreatest_spec (Nat.zero_le j) hj

def Average (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (hα : 0 < α) (u : ℝ) : Prop :=
  ∀ k : RareWeakPDETest,
    Tendsto (fun p : ℕ × ℕ => ∫ z, (v p.2).markedAt (p.1+1) hα k.asLp z ∂supply P)
      rareIteratedLimit (𝓝 (u*‖k.asLp‖^2))

theorem tests (t : Timing v) (hα : 0 < α) (h : Average v hα u)
    (hh : ∀ (j : ℕ) (k : RareWeakPDETest),
      Paid v M (fun n => centeredKernelStatistic (supply P) ((v n).markedAt j hα k.asLp))
        (fun n => cost D ((v n).relative j) k)) (k : RareWeakPDETest) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ j in atTop,
      Paid v M (fun n ω => (v n).markedAt (j+1) hα k.asLp ω -
        u*‖k.asLp‖^2) (fun _ => E j) := by
  have ht := (cost_limit t D k).add (tendsto_iff_norm_sub_tendsto_zero.mp (h k))
  rw [add_zero] at ht
  obtain ⟨E,hE,he⟩ := tolerances ht
  refine ⟨E,hE,?_⟩
  filter_upwards [he] with j hj
  obtain ⟨a,ha,c,hc,hp⟩ := hh (j+1) k
  refine ⟨a,ha,c,hc,?_⟩
  filter_upwards [hj,hp] with n hn hh
  refine (measure_mono ?_).trans hh
  intro z hz
  let Y := (v n).markedAt (j+1) hα k.asLp
  let m := ∫ z, Y z ∂supply P
  change E j + a n < ‖Y z-u*‖k.asLp‖^2‖ at hz
  change cost D ((v n).relative (j+1)) k + ‖m-u*‖k.asLp‖^2‖ ≤ E j at hn
  change cost D ((v n).relative (j+1)) k + a n < ‖Y z-m‖
  simp only [← dist_eq_norm] at hz hn ⊢
  linarith only [hn,hz,dist_triangle (Y z) m (u*‖k.asLp‖^2)]

theorem marks (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1)
    (a : ∀ n, Scan.Base (v n)) (hstart : ∀ j, ∀ᶠ n in atTop, (a n).p ≤ (v n).j-j)
    (hw : Available v a) (t : Timing v) (hm : Average v hα u) (hu' : 0 ≤ u) (hu'' : u ≤ J) :
    Nonempty (Marks v M J) := by
  obtain ⟨D,_,hh⟩ := centered h hl hb hor hlen hmv hz₁ hu ha hf hp M hα h₁ h₂ a hstart hw
  obtain ⟨d⟩ := Direct.exists_list
  exact ⟨⟨d,α,hα,u,hu',hu'',fun i => tests t hα hm hh (d.probe i)⟩⟩

end Critical.Shield.Alarm.OffBall.Source.Mark

