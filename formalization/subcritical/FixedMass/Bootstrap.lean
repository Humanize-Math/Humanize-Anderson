import FixedMass.Parameters
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Continuation of the probability estimates through the scale intervals

The flow intervals and the inserted modification intervals each have their
own parameter in `[0,1]`. The analytic inputs are the weak estimate, the
moment estimates and the strict improvements from §§3–8. The argument keeps
the probability of activation before the jump available for use at every
partial modification.
-/

namespace FixedMass

open Set
noncomputable section

structure ContinuationData where
  logScale : ℝ
  coupling : ℝ
  meanConstant : ℝ
  tailConstant : ℝ
  zMin : ℝ
  zMax : ℝ
  meanBefore : ℕ → ℝ → ℝ
  meanDuringJump : ℕ → ℝ → ℝ
  tailBefore : ℕ → ℝ → ℝ → ℝ
  tailDuringJump : ℕ → ℝ → ℝ → ℝ
  activationProbability : ℕ → ℝ
  rareRate : ℕ → ℝ
  weakBefore : ℕ → ℝ → Prop
  momentsBefore : ℕ → ℝ → Prop
  momentsDuringJump : ℕ → ℝ → Prop

namespace ContinuationData

variable (d : ContinuationData)

def meanBound : ℝ := d.meanConstant * d.coupling ^ 2

def roughBound (z : ℝ) : ℝ := Real.exp (-d.tailConstant * d.logScale * z ^ 2)

def rareBound (i : ℕ) : ℝ := Real.exp (-d.rareRate i * d.logScale)

def Rough (tail : ℝ → ℝ) : Prop :=
  ∀ z ∈ Icc d.zMin d.zMax, tail z ≤ d.roughBound z

def StrictRough (tail : ℝ → ℝ) : Prop :=
  ∀ z ∈ Icc d.zMin d.zMax, tail z < d.roughBound z

def Rare (i : ℕ) : Prop := d.activationProbability i ≤ d.rareBound i

def MeanBeforeThrough (i : ℕ) (u : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) u, |d.meanBefore i t| ≤ d.meanBound

def MeanJumpThrough (i : ℕ) (u : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) u, |d.meanDuringJump i t| ≤ d.meanBound

def Completed (i : ℕ) : Prop :=
  (∀ u ∈ Icc (0 : ℝ) 1, d.Rough (d.tailBefore i u)) ∧
    d.Rare i ∧ (∀ u ∈ Icc (0 : ℝ) 1, d.Rough (d.tailDuringJump i u))

def History (i : ℕ) : Prop := ∀ j < i, d.Completed j

/-- Every elapsed interval and jump, followed by the current flow prefix,
stays within the prescribed mean band. -/
def MeanPrefix (i : ℕ) (u : ℝ) : Prop :=
  (∀ j < i, d.MeanBeforeThrough j 1 ∧ d.MeanJumpThrough j 1) ∧
    d.MeanBeforeThrough i u

theorem rough_of_strict {tail : ℝ → ℝ} (h : d.StrictRough tail) : d.Rough tail :=
  fun z hz => (h z hz).le

end ContinuationData

/-- The scale-local estimates used in Proposition `continuation`. At the
end of a flow interval, the activation estimate precedes the moment estimate
across the modification. -/
structure ContinuationInputs (d : ContinuationData) : Prop where
  initial : d.StrictRough (d.tailBefore 0 0)
  nextTail : ∀ i, d.tailBefore (i + 1) 0 = d.tailDuringJump i 1
  weakOnInterval : ∀ i, d.History i → d.Rough (d.tailBefore i 0) →
    ∀ u ∈ Icc (0 : ℝ) 1, d.weakBefore i u
  momentEstimate : ∀ i, d.History i → ∀ u ∈ Icc (0 : ℝ) 1,
    d.MeanBeforeThrough i u → d.weakBefore i u → d.momentsBefore i u
  roughImprovement : ∀ i, d.History i → ∀ u ∈ Icc (0 : ℝ) 1,
    d.MeanBeforeThrough i u → d.weakBefore i u → d.momentsBefore i u →
    d.StrictRough (d.tailBefore i u)
  rareImprovement : ∀ i, d.History i → d.MeanBeforeThrough i 1 →
    d.weakBefore i 1 → d.momentsBefore i 1 → d.activationProbability i ≤ d.rareBound i / 2
  jumpMomentEstimate : ∀ i, d.Rare i → d.momentsBefore i 1 → ∀ u ∈ Icc (0 : ℝ) 1,
    d.MeanJumpThrough i u → d.momentsDuringJump i u
  jumpRoughImprovement : ∀ i, d.History i → d.Rare i → ∀ u ∈ Icc (0 : ℝ) 1,
    d.MeanJumpThrough i u → d.momentsDuringJump i u →
    d.StrictRough (d.tailDuringJump i u)

private theorem continuation_in_interval {d : ContinuationData} (h : ContinuationInputs d)
    {i : ℕ} (hHistory : d.History i) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hMean : d.MeanBeforeThrough i u) :
    d.weakBefore i u ∧ d.momentsBefore i u ∧ d.StrictRough (d.tailBefore i u) := by
  have hLeft : d.Rough (d.tailBefore i 0) := by
    cases i with
    | zero => exact d.rough_of_strict h.initial
    | succ j =>
      rw [h.nextTail j]
      exact (hHistory j (Nat.lt_succ_self j)).2.2 1 (by norm_num)
  have hWeak := h.weakOnInterval i hHistory hLeft u hu
  have hMoments := h.momentEstimate i hHistory u hu hMean hWeak
  exact ⟨hWeak, hMoments, h.roughImprovement i hHistory u hu hMean hWeak hMoments⟩

private theorem rare_of_pre_jump_estimates {d : ContinuationData} (h : ContinuationInputs d)
    {i : ℕ} (hHistory : d.History i) (hMean : d.MeanBeforeThrough i 1)
    (hWeak : d.weakBefore i 1) (hMoments : d.momentsBefore i 1) : d.Rare i := by
  have hHalf := h.rareImprovement i hHistory hMean hWeak hMoments
  exact hHalf.trans (div_le_self (Real.exp_pos _).le (by norm_num))

private theorem continuation_jump_prefix {d : ContinuationData} (h : ContinuationInputs d)
    {i : ℕ} (hHistory : d.History i) (hMean : d.MeanBeforeThrough i 1)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hJumpMean : d.MeanJumpThrough i u) :
    d.Rare i ∧ ∀ t ∈ Icc (0 : ℝ) u,
      d.momentsDuringJump i t ∧ d.StrictRough (d.tailDuringJump i t) := by
  obtain ⟨hWeak, hMoments, _⟩ := continuation_in_interval h hHistory (u := 1) (by norm_num) hMean
  have hRare := rare_of_pre_jump_estimates h hHistory hMean hWeak hMoments
  refine ⟨hRare, ?_⟩
  intro t ht
  have htUnit : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hu.2⟩
  have hMeanThrough : d.MeanJumpThrough i t :=
    fun s hs => hJumpMean s ⟨hs.1, hs.2.trans ht.2⟩
  have hJumpMoments := h.jumpMomentEstimate i hRare hMoments t htUnit hMeanThrough
  exact ⟨hJumpMoments, h.jumpRoughImprovement i hHistory hRare t htUnit hMeanThrough hJumpMoments⟩

/-- Proposition `continuation` up to any time in a flow interval. The
induction is over whole intervals. In particular it uses no continuity
assumption on the probability of the event defining a tail. -/
theorem continuation_on_mean_prefix {d : ContinuationData} (h : ContinuationInputs d)
    {i : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hMean : d.MeanPrefix i u) :
    d.History i ∧ ∀ t ∈ Icc (0 : ℝ) u,
      d.weakBefore i t ∧ d.momentsBefore i t ∧ d.StrictRough (d.tailBefore i t) := by
  have hHistory : d.History i := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hPrior : d.History j := fun k hk => ih k hk (hk.trans hj)
      obtain ⟨hBeforeMean, hJumpMean⟩ := hMean.1 j hj
      obtain ⟨hRare, hJump⟩ := continuation_jump_prefix h hPrior hBeforeMean
        (u := 1) (by norm_num) hJumpMean
      refine ⟨?_, hRare, fun t ht => d.rough_of_strict (hJump t ht).2⟩
      intro t ht
      have hMeanThrough : d.MeanBeforeThrough j t :=
        fun s hs => hBeforeMean s ⟨hs.1, hs.2.trans ht.2⟩
      exact d.rough_of_strict (continuation_in_interval h hPrior ht hMeanThrough).2.2
  refine ⟨hHistory, ?_⟩
  intro t ht
  apply continuation_in_interval h hHistory ⟨ht.1, ht.2.trans hu.2⟩
  intro s hs
  exact hMean.2 s ⟨hs.1, hs.2.trans ht.2⟩

/-- The activation probability is already controlled at the end of the
flow interval, before any budget on the inserted jump is used. -/
theorem continuation_before_jump {d : ContinuationData} (h : ContinuationInputs d)
    {i : ℕ} (hMean : d.MeanPrefix i 1) : d.Rare i := by
  obtain ⟨hHistory, hBefore⟩ := continuation_on_mean_prefix h (by norm_num) hMean
  obtain ⟨hWeak, hMoments, _⟩ := hBefore 1 (by norm_num)
  exact rare_of_pre_jump_estimates h hHistory hMean.2 hWeak hMoments

/-- Proposition `continuation` at a partial jump. The rare bound is proved
using the flow up to the pre-jump endpoint and then reused along the jump. -/
theorem continuation_into_jump {d : ContinuationData} (h : ContinuationInputs d)
    {i : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hMean : d.MeanPrefix i 1)
    (hJumpMean : d.MeanJumpThrough i u) :
    d.Rare i ∧ ∀ t ∈ Icc (0 : ℝ) u,
      d.momentsDuringJump i t ∧ d.StrictRough (d.tailDuringJump i t) :=
  continuation_jump_prefix h (continuation_on_mean_prefix h (by norm_num) hMean).1
    hMean.2 hu hJumpMean

open Filter Finset
open scoped BigOperators Topology

/-- Sum the bounds on the variation over complete or partial jumps, then
divide by (g^2=(lambda/sqrt L)^2). The number of jumps is at most (BL)
and (gamma) is a uniform lower bound on the rare-event exponent. -/
theorem normalized_jump_variation_le
    {L c C B gamma strength : ℝ} {n : ℕ} {rate variation : ℕ → ℝ}
    (hL : 1 ≤ L) (hlarge : gamma ≤ c * L)
    (hstrength : 0 < strength) (hC : 0 ≤ C)
    (hn : (n : ℝ) ≤ B * L) (hRate : ∀ i < n, gamma ≤ rate i)
    (hVariation : ∀ i < n, |variation i| ≤
      C * (L ^ 2 * Real.exp (-(rate i * L)) + Real.exp (-(c * L ^ 2)))) :
    (∑ i ∈ range n, |variation i|) / (strength / Real.sqrt L) ^ 2 ≤
      (2 * B * C / strength ^ 2) * (L ^ 4 * Real.exp (-(gamma * L))) := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hGaussian : Real.exp (-(c * L ^ 2)) ≤ Real.exp (-(gamma * L)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlarge hLpos.le]
  have hGaussian' : Real.exp (-(c * L ^ 2)) ≤ L ^ 2 * Real.exp (-(gamma * L)) :=
    hGaussian.trans (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hL))
  have hSum : (∑ i ∈ range n, |variation i|) ≤
      (B * L) * (C * (L ^ 2 * Real.exp (-(gamma * L)) + L ^ 2 * Real.exp (-(gamma * L)))) := by
    calc
      _ ≤ ∑ _ ∈ range n,
          C * (L ^ 2 * Real.exp (-(gamma * L)) + L ^ 2 * Real.exp (-(gamma * L))) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        have hPoisson : Real.exp (-(rate i * L)) ≤ Real.exp (-(gamma * L)) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hRate i hi') hLpos.le))
        exact (hVariation i hi').trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hPoisson (sq_nonneg _)) hGaussian') hC)
      _ = (n : ℝ) *
          (C * (L ^ 2 * Real.exp (-(gamma * L)) + L ^ 2 * Real.exp (-(gamma * L)))) := by
        rw [sum_const, nsmul_eq_mul, card_range]
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)
  refine (div_le_div_of_nonneg_right hSum (sq_nonneg _)).trans_eq ?_
  rw [div_pow, Real.sq_sqrt hLpos.le]
  field_simp [hstrength.ne', hLpos.ne']
  ring

/-- The accumulated jump variation is (o(g^2)), as required for the
outward-drift shooting argument. -/
theorem tendsto_normalized_jump_variation
    {c C B gamma strength : ℝ} {n : ℝ → ℕ} {rate variation : ℝ → ℕ → ℝ}
    (hc : 0 < c) (hgamma : 0 < gamma) (hstrength : 0 < strength) (hC : 0 ≤ C)
    (hn : ∀ᶠ L in atTop, ((n L) : ℝ) ≤ B * L)
    (hRate : ∀ᶠ L in atTop, ∀ i < n L, gamma ≤ rate L i)
    (hVariation : ∀ᶠ L in atTop, ∀ i < n L, |variation L i| ≤
      C * (L ^ 2 * Real.exp (-(rate L i * L)) + Real.exp (-(c * L ^ 2)))) :
    Tendsto (fun L => (∑ i ∈ range (n L), |variation L i|) / (strength / Real.sqrt L) ^ 2)
      atTop (𝓝 0) := by
  have hUpper : Tendsto (fun L : ℝ => (2 * B * C / strength ^ 2) *
      (L ^ (4 : ℕ) * Real.exp (-(gamma * L)))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      polynomial_exponential_budget hgamma (↑(4 : ℕ)) (2 * B * C / strength ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun L => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (gamma / c),
    hn, hRate, hVariation] with L hL hlarge hcount hrate hvariation
  have hlarge' : gamma ≤ c * L := by simpa only [mul_comm L c] using (div_le_iff₀ hc).mp hlarge
  exact normalized_jump_variation_le hL hlarge' hstrength hC
    hcount hrate hvariation

end

end FixedMass
