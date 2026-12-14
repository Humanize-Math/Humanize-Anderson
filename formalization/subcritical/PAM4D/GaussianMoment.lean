import PAM4D.Gaussian
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Characteristic functions from moments

The Taylor expansion is along the real segment from zero to one. The
complex phase has unit norm on this segment, so the error is controlled
by a single absolute moment, even when the observation is unbounded.
-/

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

noncomputable section

namespace PAM4D

private def unitPhase (x : ℝ) (s : ℝ) : ℂ :=
  Complex.exp ((s : ℂ) * ((x : ℂ) * Complex.I))

private theorem unitPhase_deriv (x s : ℝ) :
    HasDerivAt (unitPhase x) (unitPhase x s * ((x : ℂ) * Complex.I)) s := by
  simpa only [unitPhase, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
    ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const ((x : ℂ) * Complex.I)).cexp

private theorem unitPhase_contDiff (x : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (unitPhase x) :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem iteratedDerivWithin_unitPhase (x : ℝ) (n : ℕ) :
    EqOn (iteratedDerivWithin n (unitPhase x) (Icc 0 1))
      (fun s : ℝ ↦ ((x : ℂ) * Complex.I) ^ n * unitPhase x s) (Icc 0 1) := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hs)]
    rw [((unitPhase_deriv x s).const_mul (((x : ℂ) * Complex.I) ^ n)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) s hs)]
    rw [pow_succ]
    ring

private def phasePowerSum (x : ℝ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), ((x : ℂ) * Complex.I) ^ r / (r ! : ℂ)

private theorem taylorWithinEval_unitPhase (x : ℝ) (n : ℕ) :
    taylorWithinEval (unitPhase x) n (Icc 0 1) 0 1 = phasePowerSum x n := by
  induction n with
  | zero => simp [phasePowerSum, unitPhase]
  | succ n ih =>
    have hsum : phasePowerSum x (n + 1) = phasePowerSum x n +
        ((x : ℂ) * Complex.I) ^ (n + 1) / ((n + 1) ! : ℂ) := Finset.sum_range_succ _ _
    rw [taylorWithinEval_succ, ih, hsum,
      iteratedDerivWithin_unitPhase x (n + 1) (by norm_num)]
    congr 1
    have h₀ : unitPhase x 0 = 1 := by simp [unitPhase]
    dsimp only
    rw [h₀, mul_one]
    simp only [sub_zero, one_pow, mul_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring

/-- Every power-series cut has a uniform pointwise remainder bound on the
imaginary axis, with polynomial growth in the phase parameter. -/
theorem norm_unitPhase_sub_powerSum (x : ℝ) (n : ℕ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
        ∑ r ∈ Finset.range (n + 1), ((x : ℂ) * Complex.I) ^ r / (r ! : ℂ)‖ ≤
      |x| ^ (n + 1) / (n ! : ℝ) := by
  have hnorm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (n + 1) (unitPhase x) (Icc 0 1) s‖ ≤ |x| ^ (n + 1) := by
    rw [iteratedDerivWithin_unitPhase x (n + 1) hs, norm_mul, norm_pow]
    have hphase : ‖unitPhase x s‖ = 1 := by
      unfold unitPhase
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    simp [hphase, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have ht := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) (x := 1) (n := n)
    (by norm_num) (unitPhase_contDiff x _).contDiffOn (by norm_num) hnorm
  rw [taylorWithinEval_unitPhase] at ht
  simpa [unitPhase, phasePowerSum] using ht

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The truncation of the characteristic function formed from the
actual Bochner moments. -/
def characteristicMomentSum (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1),
    (((t : ℂ) * Complex.I) ^ r / (r ! : ℂ)) * ((∫ ω, X ω ^ r ∂μ : ℝ) : ℂ)

/-- Passage from moments to a finite characteristic-function
approximation with an explicit even-moment remainder. -/
theorem characteristicMomentSum_error [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hpow : ∀ r : ℕ, Integrable (fun ω ↦ X ω ^ r) μ)
    (t : ℝ) (n : ℕ) (hn : Even (n + 1)) :
    ‖testedCharacteristic μ X t - characteristicMomentSum μ X t n‖ ≤
      (|t| ^ (n + 1) / (n ! : ℝ)) * (∫ ω, X ω ^ (n + 1) ∂μ) := by
  let F (ω : Ω) : ℂ := Complex.exp ((((t * X ω : ℝ) : ℂ)) * Complex.I)
  let p (r : ℕ) (ω : Ω) : ℂ := (((t : ℂ) * Complex.I) ^ r / (r ! : ℂ)) * (X ω : ℂ) ^ r
  have hF : Integrable F μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · have hcont : Continuous fun y : ℝ ↦ Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
      exact (hcont.measurable.comp hX).aestronglyMeasurable
    · exact (Complex.norm_exp_ofReal_mul_I (t * X ω)).le
  have hp (r : ℕ) : Integrable (p r) μ := by
    simpa only [p, ← Complex.ofReal_pow] using (hpow r).ofReal.const_mul
      (((t : ℂ) * Complex.I) ^ r / (r ! : ℂ))
  have hpSum : Integrable (fun ω ↦ ∑ r ∈ Finset.range (n + 1), p r ω) μ :=
    integrable_finset_sum _ (fun r _ ↦ hp r)
  have hpoly :
      (∫ ω, ∑ r ∈ Finset.range (n + 1), p r ω ∂μ) = characteristicMomentSum μ X t n := by
    rw [integral_finset_sum _ (fun r _ ↦ hp r), characteristicMomentSum]
    apply Finset.sum_congr rfl
    intro r _
    simp only [p, integral_const_mul, ← Complex.ofReal_pow, integral_complex_ofReal]
  change ‖(∫ ω, F ω ∂μ) - characteristicMomentSum μ X t n‖ ≤ _
  rw [← hpoly, ← integral_sub hF hpSum, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hpow (n + 1)).const_mul (|t| ^ (n + 1) / (n ! : ℝ)))
  apply Eventually.of_forall
  intro ω
  have h := norm_unitPhase_sub_powerSum (t * X ω) n
  have hsum : (∑ r ∈ Finset.range (n + 1), (((t * X ω : ℝ) : ℂ) * Complex.I) ^ r / (r ! : ℂ)) =
      ∑ r ∈ Finset.range (n + 1), p r ω := by
    apply Finset.sum_congr rfl
    intro r _
    simp only [p, Complex.ofReal_mul, mul_pow, div_eq_mul_inv]
    ring
  rw [hsum, abs_mul, mul_pow, hn.pow_abs (X ω)] at h
  change ‖F ω - ∑ r ∈ Finset.range (n + 1), p r ω‖ ≤ _
  exact h.trans_eq (by ring)

/-- The finite power-series sum evaluated at an abstract moment sequence. -/
def momentPolynomial (m : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), (((t : ℂ) * Complex.I) ^ r / (r ! : ℂ)) * (m r : ℂ)

/-- A sequence of moment approximations suffices for convergence of the
characteristic functions once a Taylor cutoff controls both tails. -/
theorem tendsto_testedCharacteristic_of_momentPolynomial [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {m : ℕ → ℝ} {t : ℝ} {z : ℂ}
    (hX : ∀ j, Measurable (X j))
    (hpow : ∀ j r : ℕ, Integrable (fun ω ↦ X j ω ^ r) μ)
    (hm : ∀ r : ℕ, Tendsto (fun j ↦ ∫ ω, X j ω ^ r ∂μ) atTop (𝓝 (m r)))
    (happrox : ∀ η > 0, ∃ n : ℕ, Even (n + 1) ∧
      (|t| ^ (n + 1) / (n ! : ℝ)) * m (n + 1) < η ∧ ‖momentPolynomial m t n - z‖ < η) :
    Tendsto (fun j ↦ testedCharacteristic μ (X j) t) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨n, hn, htail, hlimit⟩ := happrox (η / 3) (by linarith)
  have hsum : Tendsto (fun j ↦ characteristicMomentSum μ (X j) t n) atTop
      (𝓝 (momentPolynomial m t n)) := by
    unfold characteristicMomentSum momentPolynomial
    apply tendsto_finset_sum
    intro r _
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (hm r)
    exact tendsto_const_nhds.mul h
  have herr := (hm (n + 1)).const_mul (|t| ^ (n + 1) / (n ! : ℝ))
  filter_upwards [herr.eventually (Iio_mem_nhds htail),
    (Metric.tendsto_nhds.mp hsum) (η / 3) (by linarith)] with j hj hpoly
  have h₁ := characteristicMomentSum_error (hX j) (hpow j) t n hn
  have h₂ := dist_triangle (testedCharacteristic μ (X j) t)
      (characteristicMomentSum μ (X j) t n) z
  have h₃ := dist_triangle (characteristicMomentSum μ (X j) t n)
      (momentPolynomial m t n) z
  simp only [dist_eq_norm] at h₂ h₃ hpoly ⊢
  exact h₂.trans_lt (by linarith)

/-- The moments of the centered Gaussian, in factorial form. -/
def gaussianFactorialMoment (v : ℝ) (r : ℕ) : ℝ :=
  if Even r then (r ! : ℝ) * (v / 2) ^ (r / 2) / ((r / 2) ! : ℝ) else 0

theorem gaussianFactorialMoment_even (v : ℝ) (j : ℕ) :
    gaussianFactorialMoment v (2 * j) = ((2 * j) ! : ℝ) * (v / 2) ^ j / (j ! : ℝ) := by
  have hev : Even (2 * j) := ⟨j, two_mul j⟩
  rw [gaussianFactorialMoment, if_pos hev, show (2 * j) / 2 = j by omega]

theorem gaussianFactorialMoment_odd (v : ℝ) (j : ℕ) :
    gaussianFactorialMoment v (2 * j + 1) = 0 := by
  rw [gaussianFactorialMoment, if_neg]
  rw [Nat.even_iff]
  omega

theorem gaussianFactorialMoment_recurrence (v : ℝ) (n : ℕ) :
    gaussianFactorialMoment v (n + 2) = (n + 1 : ℝ) * v * gaussianFactorialMoment v n := by
  by_cases hn : Even n
  · obtain ⟨j, rfl⟩ := hn
    rw [← two_mul, show 2 * j + 2 = 2 * (j + 1) by omega,
      gaussianFactorialMoment_even, gaussianFactorialMoment_even]
    have hF : ((2 * (j + 1)) ! : ℝ) =
        (2 * j + 2 : ℝ) * (2 * j + 1 : ℝ) * ((2 * j) ! : ℝ) := by
      rw [show 2 * (j + 1) = ((2 * j) + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      ring
    have hF' : ((j + 1) ! : ℝ) = (j + 1 : ℝ) * (j ! : ℝ) := by simp [Nat.factorial_succ]
    rw [hF, hF', pow_succ]
    have hne : (j + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    ring
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    obtain ⟨j, rfl⟩ := ho
    rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega,
      gaussianFactorialMoment_odd, gaussianFactorialMoment_odd, mul_zero]

private theorem gaussianFactorialMoment_term (v t : ℝ) (j : ℕ) :
    (((t : ℂ) * Complex.I) ^ (2 * j) / ((2 * j) ! : ℂ)) * (gaussianFactorialMoment v (2 * j) : ℂ) =
      (((-(v * t ^ 2) / 2 : ℝ) : ℂ) ^ j / (j ! : ℂ)) := by
  rw [gaussianFactorialMoment_even, pow_mul, mul_pow, Complex.I_sq]
  push_cast
  have hne : (((2 * j) ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne' : ((j ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc
    _ = (((t : ℂ) ^ 2 * (-1)) ^ j * ((v : ℂ) / 2) ^ j) / (j ! : ℂ) := by
      field_simp [hne, hne']
      ring
    _ = _ := by
      rw [← mul_pow, show (t : ℂ) ^ 2 * (-1) * ((v : ℂ) / 2) =
        -((v : ℂ) * (t : ℂ) ^ 2) / 2 by ring]

private theorem gaussianFactorialMoment_cut (v t : ℝ) (j : ℕ) :
    momentPolynomial (gaussianFactorialMoment v) t (2 * j + 1) =
      ∑ k ∈ Finset.range (j + 1), ((-(v * t ^ 2) / 2 : ℝ) : ℂ) ^ k / (k ! : ℂ) := by
  induction j with
  | zero =>
    have h₁ : gaussianFactorialMoment v 1 = 0 := gaussianFactorialMoment_odd v 0
    simp [momentPolynomial, Finset.sum_range_succ, h₁,
      show gaussianFactorialMoment v 0 = 1 by simpa using gaussianFactorialMoment_even v 0]
  | succ j ih =>
    have hstep : 2 * (j + 1) + 1 + 1 = (2 * j + 1 + 1) + 1 + 1 := by omega
    have h₀ : (2 * j + 1 + 1) = 2 * (j + 1) := by omega
    have h₁ : (2 * j + 1 + 1) + 1 = 2 * (j + 1) + 1 := by omega
    rw [momentPolynomial, hstep, Finset.sum_range_succ, Finset.sum_range_succ,
      ← momentPolynomial, ih, h₀, h₁, gaussianFactorialMoment_odd,
      Complex.ofReal_zero, mul_zero, add_zero, gaussianFactorialMoment_term]
    exact (Finset.sum_range_succ _ (j + 1)).symm

private theorem gaussianFactorialMoment_taylor_tail (v t : ℝ) :
    Tendsto (fun j : ℕ ↦ (|t| ^ ((2 * j + 1) + 1) / ((2 * j + 1) ! : ℝ)) *
      gaussianFactorialMoment v ((2 * j + 1) + 1)) atTop (𝓝 0) := by
  have h := (Real.summable_pow_div_factorial (v * t ^ 2 / 2)).tendsto_atTop_zero.const_mul (v * t ^ 2)
  rw [mul_zero] at h
  apply h.congr
  intro j
  rw [show (2 * j + 1) + 1 = 2 * (j + 1) by omega, gaussianFactorialMoment_even,
    (show Even (2 * (j + 1)) from ⟨j + 1, two_mul _⟩).pow_abs t]
  have hfac₁ : ((j + 1) ! : ℝ) = (j + 1 : ℝ) * (j ! : ℝ) := by
    simp [Nat.factorial_succ]
  have hfac₂ : ((2 * (j + 1)) ! : ℝ) = (2 * (j + 1) : ℝ) * ((2 * j + 1) ! : ℝ) := by
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  rw [hfac₁, hfac₂, pow_mul, pow_succ (t ^ 2), pow_succ (v / 2)]
  simp only [div_pow, mul_pow]
  have hne₁ : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne₂ : ((2 * j + 1) ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne₃ : (j + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hne₁, hne₂, hne₃]
  ring

/-- The Gaussian determinacy argument for any sequence of distributions
with the explicit Gaussian factorial moment limits. -/
theorem tendsto_testedCharacteristic_of_gaussianFactorialMoments [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {v : ℝ} (hX : ∀ j, Measurable (X j))
    (hpow : ∀ j r : ℕ, Integrable (fun ω ↦ X j ω ^ r) μ)
    (hm : ∀ r : ℕ, Tendsto (fun j ↦ ∫ ω, X j ω ^ r ∂μ) atTop (𝓝 (gaussianFactorialMoment v r)))
    (t : ℝ) :
    Tendsto (fun j ↦ testedCharacteristic μ (X j) t) atTop (𝓝 (centeredGaussianChar v t)) := by
  refine tendsto_testedCharacteristic_of_momentPolynomial hX hpow hm ?_
  intro η hη
  let z : ℂ := ((-(v * t ^ 2) / 2 : ℝ) : ℂ)
  have hs : HasSum (fun k : ℕ ↦ z ^ k / (k ! : ℂ)) (centeredGaussianChar v t) := by
    rw [centeredGaussianChar, Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ℂ z
  have ht := hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have he := gaussianFactorialMoment_taylor_tail v t
  have hgood := (he.eventually (Iio_mem_nhds hη)).and (Metric.tendsto_nhds.mp ht η hη)
  obtain ⟨j, hj, hj'⟩ := hgood.exists
  refine ⟨2 * j + 1, ⟨j + 1, by omega⟩, hj, ?_⟩
  rw [gaussianFactorialMoment_cut]
  exact hj'

section PairPartitions

variable {α : Type*} [DecidableEq α]

private def IsPairing (s : Finset α) (P : Finset (Finset α)) : Prop :=
  (∀ a ∈ P, a ⊆ s) ∧ (∀ a ∈ P, a.card = 2) ∧
    (∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b) ∧
    (∀ x ∈ s, ∃ a ∈ P, x ∈ a)

private def pairings (s : Finset α) : Finset (Finset (Finset α)) := by
  classical
  exact s.powerset.powerset.filter (IsPairing s)

omit [DecidableEq α] in
private theorem mem_pairings {s : Finset α} {P : Finset (Finset α)} :
    P ∈ pairings s ↔ IsPairing s P := by
  classical
  constructor
  · intro hm
    exact (Finset.mem_filter.mp hm).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun a ha ↦
      Finset.mem_powerset.mpr (hp.1 a ha)), hp⟩

private theorem pair_in_pairing {s : Finset α} {P : Finset (Finset α)} {x : α}
    (hx : x ∈ s) (hP : IsPairing s P) :
    ∃ y ∈ s.erase x, ({x, y} : Finset α) ∈ P := by
  obtain ⟨a, ha, hxa⟩ := hP.2.2.2 x hx
  have hr : (a.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxa, hP.2.1 a ha]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hr
  have hya : y ∈ a.erase x := by rw [hy]; simp
  have hyx := (Finset.mem_erase.mp hya).1
  have hys := hP.1 a ha (Finset.mem_of_mem_erase hya)
  refine ⟨y, Finset.mem_erase.mpr ⟨hyx, hys⟩, ?_⟩
  rwa [← hy, Finset.insert_erase hxa]

private theorem pairing_erase {s : Finset α} {P : Finset (Finset α)} {x y : α}
    (hP : IsPairing s P) (hpair : ({x, y} : Finset α) ∈ P) :
    IsPairing ((s.erase x).erase y) (P.erase {x, y}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha z hz
    have ha' := Finset.mem_erase.mp ha
    have hdis := hP.2.2.1 a ha'.2 {x, y} hpair ha'.1
    have hzx : z ≠ x := fun he ↦ Finset.disjoint_left.mp hdis hz (by simp [he])
    have hzy : z ≠ y := fun he ↦ Finset.disjoint_left.mp hdis hz (by simp [he])
    exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hP.1 a ha'.2 hz⟩⟩
  · exact fun a ha ↦ hP.2.1 a (Finset.mem_of_mem_erase ha)
  · exact fun a ha b hb hn ↦ hP.2.2.1 a (Finset.mem_of_mem_erase ha)
      b (Finset.mem_of_mem_erase hb) hn
  · intro z hz
    have hzy := (Finset.mem_erase.mp hz).1
    have hz' := Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)
    obtain ⟨a, ha, hza⟩ := hP.2.2.2 z hz'.2
    refine ⟨a, Finset.mem_erase.mpr ⟨?_, ha⟩, hza⟩
    intro he
    rw [he] at hza
    simp [hz'.1, hzy] at hza

private theorem pairing_insert {s : Finset α} {P : Finset (Finset α)} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s.erase x)
    (hP : IsPairing ((s.erase x).erase y) P) :
    IsPairing s (insert {x, y} P) := by
  have hy' := Finset.mem_erase.mp hy
  have hsub : ({x, y} : Finset α) ⊆ s := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · simpa only [Finset.mem_singleton.mp hz] using hy'.2
  have hrest (a : Finset α) (ha : a ∈ P) : Disjoint {x, y} a := by
    apply Finset.disjoint_left.mpr
    intro z hz hza
    have hh := Finset.mem_erase.mp (hP.1 a ha hza)
    have hh' := Finset.mem_erase.mp hh.2
    simp [hh.1, hh'.1] at hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hsub
    · exact (hP.1 a ha).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp [Ne.symm hy'.1]
    · exact hP.2.1 a ha
  · intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hne rfl).elim
    · exact hrest b hb
    · exact (hrest a ha).symm
    · exact hP.2.2.1 a ha b hb hne
  · intro z hz
    by_cases hzx : z = x
    · exact ⟨{x, y}, Finset.mem_insert_self _ _, by simp [hzx]⟩
    by_cases hzy : z = y
    · exact ⟨{x, y}, Finset.mem_insert_self _ _, by simp [hzy]⟩
    obtain ⟨a, ha, hza⟩ := hP.2.2.2 z
      (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩)
    exact ⟨a, Finset.mem_insert_of_mem ha, hza⟩

private theorem pair_not_mem_remaining {s : Finset α} {P : Finset (Finset α)} {x y : α}
    (hP : IsPairing ((s.erase x).erase y) P) : ({x, y} : Finset α) ∉ P := by
  intro hp
  have hx := hP.1 {x, y} hp (by simp : x ∈ ({x, y} : Finset α))
  exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1 rfl

private theorem pairings_split {s : Finset α} {x : α} (hx : x ∈ s) :
    pairings s = (s.erase x).biUnion fun y ↦
      (pairings ((s.erase x).erase y)).image (insert {x, y}) := by
  ext P
  constructor
  · intro hP
    obtain ⟨y, hy, hp⟩ := pair_in_pairing hx (mem_pairings.mp hP)
    refine Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr
      ⟨P.erase {x, y}, mem_pairings.mpr (pairing_erase (mem_pairings.mp hP) hp), ?_⟩⟩
    exact Finset.insert_erase hp
  · intro hP
    obtain ⟨y, hy, hI⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hI
    exact mem_pairings.mpr (pairing_insert hx hy (mem_pairings.mp hQ))

private theorem pairing_images_disjoint {s : Finset α} {x : α} (hx : x ∈ s) :
    (↑(s.erase x) : Set α).PairwiseDisjoint fun y ↦
      (pairings ((s.erase x).erase y)).image (insert ({x, y} : Finset α)) := by
  intro y hy z hz hyz
  apply Finset.disjoint_left.mpr
  intro P hPy hPz
  obtain ⟨Qy, hQy, hyP⟩ := Finset.mem_image.mp hPy
  obtain ⟨Qz, hQz, hzP⟩ := Finset.mem_image.mp hPz
  have hPy' : ({x, y} : Finset α) ∈ P := hyP ▸ Finset.mem_insert_self _ _
  have hPz' : ({x, z} : Finset α) ∈ P := hzP ▸ Finset.mem_insert_self _ _
  have hP : IsPairing s P := hyP ▸ pairing_insert hx hy (mem_pairings.mp hQy)
  have hne : ({x, y} : Finset α) ≠ {x, z} := by
    intro he
    have hmem : y ∈ ({x, z} : Finset α) := he ▸ (by simp : y ∈ ({x, y} : Finset α))
    have hyx := (Finset.mem_erase.mp (show y ∈ s.erase x from hy)).1
    simp [hyx, hyz] at hmem
  exact Finset.disjoint_left.mp (hP.2.2.1 _ hPy' _ hPz' hne)
    (by simp : x ∈ ({x, y} : Finset α)) (by simp : x ∈ ({x, z} : Finset α))

private def pairMomentOn (v : ℝ) (s : Finset α) : ℝ :=
  ∑ P ∈ pairings s, v ^ P.card

private theorem pairMomentOn_recurrence {s : Finset α} {x : α} (hx : x ∈ s) (v : ℝ) :
    pairMomentOn v s = ∑ y ∈ s.erase x, v * pairMomentOn v ((s.erase x).erase y) := by
  rw [pairMomentOn, pairings_split hx, Finset.sum_biUnion (pairing_images_disjoint hx)]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_image]
  · rw [pairMomentOn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P hP
    rw [Finset.card_insert_of_not_mem (pair_not_mem_remaining (mem_pairings.mp hP)), pow_succ']
  · intro P hP Q hQ he
    have hp := pair_not_mem_remaining (mem_pairings.mp hP)
    have hq := pair_not_mem_remaining (mem_pairings.mp hQ)
    have h := congrArg (fun F : Finset (Finset α) ↦ F.erase {x, y}) he
    simpa [Finset.erase_insert hp, Finset.erase_insert hq] using h

omit [DecidableEq α] in
private theorem pairings_empty : pairings (∅ : Finset α) = {∅} := by
  ext P
  rw [mem_pairings, Finset.mem_singleton]
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro a ha
    have ha' := Finset.card_le_card (h.1 a ha)
    rw [h.2.1 a ha, Finset.card_empty] at ha'
    omega
  · rintro rfl
    simp [IsPairing]

omit [DecidableEq α] in
private theorem pairings_card_one {s : Finset α} (hs : s.card = 1) : pairings s = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro P hm
  have h := mem_pairings.mp hm
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨a, ha, _⟩ := h.2.2.2 x hx
  have ha' := Finset.card_le_card (h.1 a ha)
  rw [h.2.1 a ha, hs] at ha'
  omega

private theorem pairMomentOn_eq_factorial (v : ℝ) :
    ∀ (n : ℕ) (s : Finset α), s.card = n → pairMomentOn v s = gaussianFactorialMoment v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs
    cases n with
    | zero =>
      rw [Finset.card_eq_zero.mp hs, pairMomentOn, pairings_empty]
      simp [gaussianFactorialMoment]
    | succ n =>
      cases n with
      | zero =>
        rw [pairMomentOn, pairings_card_one hs, Finset.sum_empty]
        exact (gaussianFactorialMoment_odd v 0).symm
      | succ n =>
        have hcard : s.card = n + 2 := hs
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        rw [pairMomentOn_recurrence hx]
        have hterm : ∀ y ∈ s.erase x, pairMomentOn v ((s.erase x).erase y) =
            gaussianFactorialMoment v n := by
          intro y hy
          apply ih n (by omega)
          rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hcard]
          omega
        rw [Finset.sum_congr rfl (fun y hy ↦ congrArg (v * ·) (hterm y hy)),
          Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx, hcard,
          show n + 2 - 1 = n + 1 by omega, Nat.cast_add, Nat.cast_one]
        simpa only [Nat.succ_eq_add_one, add_assoc, mul_assoc] using
          (gaussianFactorialMoment_recurrence v n).symm

/-- Evaluating the Wick pair-partition sum by deleting the block of one
fixed slot gives the Gaussian factorial moments. -/
theorem gaussianPairMoment_eq_factorial (v : ℝ) (r : ℕ) :
    gaussianPairMoment v r = gaussianFactorialMoment v r := by
  classical
  have hsets : (slotPartitions r).filter (fun blocks ↦ ∀ B ∈ blocks, B.card = 2) =
      pairings (Finset.univ : Finset (Fin r)) := by
    ext P
    rw [mem_pairings, Finset.mem_filter, slotPartitions, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, IsPairing, Finset.subset_univ, implies_true]
    constructor
    · rintro ⟨⟨_, hdis, hcov⟩, hcard⟩
      exact ⟨hcard, hdis, fun x _ ↦ hcov x⟩
    · rintro ⟨hcard, hdis, hcov⟩
      exact ⟨⟨fun B hB ↦ Finset.card_pos.mp (by rw [hcard B hB]; norm_num), hdis,
        fun x ↦ hcov x trivial⟩, hcard⟩
  unfold gaussianPairMoment
  rw [hsets]
  exact pairMomentOn_eq_factorial v r Finset.univ (by simp)

/-- The Gaussian method of moments used in the tagged covariance argument
is derived from the finite Taylor estimate and the Wick partition count. -/
theorem gaussianMomentCriterion [IsFiniteMeasure μ] : GaussianMomentCriterion μ := by
  intro X v _ hX hpow hm t
  exact tendsto_testedCharacteristic_of_gaussianFactorialMoments hX hpow
    (fun r ↦ by simpa only [gaussianPairMoment_eq_factorial] using hm r) t

end PairPartitions

end PAM4D
