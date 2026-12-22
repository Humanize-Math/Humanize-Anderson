import Critical.TransitEndLayer

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitEndStageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {q : Seed.Plan β} (m : Method q.setup) {N L B c x : ℝ}
  (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))


open Trajectory.Chart
variable {W φ m i r hn hG} {scope : Course (Space Ω) m → Prop}

private theorem budget (q : Plan β) :
    ∀ᶠ N in atTop, ∀ {i : Cutoff} {τ : ℝ} (r : Mesh q.setup N τ), N ≤ i.length →
      (r.k:ℝ)*Decay.fee q.setup.M ⌊i.length⌋₊ ≤ 1 ∧ 2*Real.pi*Real.sqrt (r.t r.k) ≤ 1 := by
  let A := 4096*Real.exp 4*q.setup.M
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4*q.setup.loss.K*A),
    eventually_ge_atTop (2*Real.pi/β)] with N hn hl hp
  intro i τ r hi
  have hn' : 0 < N := by linarith only [hn]
  constructor
  · have ht : N/2 ≤ (⌊i.length⌋₊:ℝ) := by
      linarith only [Nat.lt_floor_add_one i.length,hn,hi]
    have hm := q.setup.nonneg
    have hu : 0 < (⌊i.length⌋₊:ℝ) := by linarith only [hn,ht]
    rw [Decay.fee,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right r.count (by positivity)).trans
      ((le_trans (le_of_eq (by unfold A;ring))
        (mul_le_mul_of_nonneg_right hl (show 0 ≤ N/4 by positivity))).trans
        ((le_of_eq (by ring : N*(N/4) = (N/2)^2)).trans (pow_le_pow_left₀ (by positivity) ht 2)))
  · rw [r.stop,show -2*β*N = 2*(-(β*N)) by ring,two_mul (-(β*N)),Real.exp_add,← sq,
      Real.sqrt_sq (Real.exp_pos _).le,Real.exp_neg,
      ← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact ((div_le_iff₀ q.beta).mp hp).trans ((le_of_eq (mul_comm N β)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

/-- All terminal charges are assessed with the actual mesh.
The two histories need not coincide at the alarm times. -/
theorem SurveyBounds.end_stage (h : SurveyBounds W φ m L B scope (|m.badRate|+12))
    (hl : 0 ≤ L) (hb : 0 < B) (norms : Collar.normalized m) :
    ∀ᶠ N in atTop, ∀ {i : Cutoff} {x : ℝ} {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
    N ≤ i.length → i.length ≤ 2*N → matrixCube G ((10*q.setup.δ)/256) →
    Principal (matrixKinetic G hG) → |x| ≤ 2*β/1000 →
    ∃ (J p p' : ℕ) (K C D : ℝ), m.EndReady W φ i r hG J p p' K C D x ∧
      ∀ c : ℝ, |c-1| ≤ L/i.ε^2 → RunsIn W φ scope L B N i c x hG →
        m.EndReading W φ i r hn hG J p p' K x c := by
  obtain ⟨J,p,p',K,hj⟩ := h.end_counts hl hb
  obtain ⟨C,D,hC,hD,hmax⟩ := end_maximal q
  obtain ⟨d⟩ := h.family
  obtain ⟨A,hA⟩ := h.uniform
  obtain ⟨T,ht⟩ := q.setup.good
  let M := 1 + Real.log (8*(L+B+1))/2
  filter_upwards [hj,m.end_prices C D J (packingPower (J+1) p'),m.compressed W φ d.profiles (2*J),
    fits q.setup m.width.B,m.mixed_eventually,budget q,eventually_ge_atTop T,eventually_ge_atTop A,
    eventually_ge_atTop (m.width.B / m.C + 1),eventually_ge_atTop (3:ℝ),
    eventually_ge_atTop (4/β),eventually_ge_atTop (20*M/β)] with N hj' hp hc hf hm hu hg ha hd hn hs hh
  intro i x G hG h₀ r hi hi' hne hpr hx
  obtain ⟨hw,he,hz⟩ := hj'
  obtain ⟨hu₁,hu₂⟩ := hu r hi
  have ht' : 0 ≤ N := by linarith only [hn]
  have hw' : m.width.B ≤ m.C * (⌊i.length⌋₊:ℝ) := by
    rw [mul_comm m.C,← div_le_iff₀ m.size]
    linarith only [hd,hi,Nat.lt_floor_add_one i.length]
  refine ⟨J,p,p',K,C,D,⟨hw,he,hp,hC,hD,hmax,hc,norms,hf i hi,ht N hg i hi,
    hpr,hne,hu₁,r.unit _ le_rfl,hu₂,hw',hm r (by linarith only [ht']),hl,hb,
    by linarith only [hn],by linarith only [Nat.lt_floor_add_one i.length,hn,hi],
    hi,hi',?_,hx,?_⟩,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm,mul_comm β]
    exact (div_le_iff₀ q.beta).mp hh
  · linarith only [(div_le_iff₀ q.beta).mp hs]
  intro c h₁ h₂
  exact ⟨h₁,h.origin _ (h₂ h₀ r),(hA N i c x hG (ha.trans hi) h₂).1,
    hz (c := c) (x := x) hG h₀ r (h₂ h₀ r)⟩

end Critical.Shield.Method

