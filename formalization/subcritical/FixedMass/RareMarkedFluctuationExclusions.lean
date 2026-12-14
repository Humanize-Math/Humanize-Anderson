import FixedMass.RareMarkedFluctuationSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.Nat.Pairing

/-! The marked starting observation and its subsequent block exclusions
can be included in the original simultaneous selection. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section
namespace FixedMass

theorem exists_marked_fluctuation_block_exclusions
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {X : Type*} [NormedAddCommGroup X] (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {I J : ℝ} (hJ : I < J)
    (F A : ℕ → ℕ → ∀ n, Ω n → X) (D : ℕ → ℕ → ℕ → ∀ n, Ω n → X)
    (N : ℕ → ℕ → ℕ) (z : ℕ → ℕ → ℝ) (hz : ∀ k n, 0 ≤ z k n)
    (b a : ℕ → ℕ → ℝ) (a₀ : ℕ → ℕ → ℕ → ℝ)
    (hb : ∀ k i, 0 ≤ b k i) (hSum : ∀ k, Summable (b k))
    (C : ℕ → ℕ → ℕ → ℝ) (p : ℕ)
    (hCard : ∀ k j, ∀ᶠ n in atTop, (1+(N j n:ℝ))*C k j n ≤ a k j*(L n)^p)
    (hTel : ∀ k j, ∀ᶠ n in atTop, ∀ ω, F k j n ω = A k j n ω+
      ∑ i ∈ Finset.range (N j n), D k j (j+i) n ω)
    (hStart : ∀ k j, ∀ᶠ n in atTop, μ n {ω | a₀ k j n < ‖A k j n ω‖} ≤
      ENNReal.ofReal (C k j n*Real.exp (-((J+1)*L n))))
    (hStep : ∀ k j, ∀ᶠ n in atTop, ∀ i < N j n, μ n {ω | b k (j+i)+z k n < ‖D k j (j+i) n ω‖} ≤
      ENNReal.ofReal (C k j n*Real.exp (-((J+1)*L n))))
    (hSmall : ∀ k j, Tendsto (fun n => a₀ k j n+(N j n:ℝ)*z k n) atTop (𝓝 0)) :
    ∃ Bad : ℕ → ∀ n, Set (Ω n),
      (∀ k, ∃ d > I, ∀ᶠ n in atTop, μ n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-d*L n))) ∧
      ∀ (θ : ℕ → ℕ) (ω : ∀ n, Ω (θ n)), StrictMono θ →
        (∀ k, ∀ᶠ n in atTop, ω n ∉ Bad k (θ n)) →
        ∀ k, Tendsto (fun v : ℕ × ℕ => F k v.1 (θ v.2) (ω v.2)) rareIteratedLimit (𝓝 0) := by
  let B₀ (k j n : ℕ) := {ω | a₀ k j n < ‖A k j n ω‖}
  let B₁ (k j n : ℕ) (i : Fin (N j n)) := {ω | b k (j+i.val)+z k n < ‖D k j (j+i.val) n ω‖}
  let Bad (l n : ℕ) := B₀ l.unpair.1 l.unpair.2 n ∪ ⋃ i, B₁ l.unpair.1 l.unpair.2 n i
  have hB (k j : ℕ) : ∀ᶠ n in atTop, μ n (B₀ k j n ∪ ⋃ i, B₁ k j n i) ≤
      ENNReal.ofReal (Real.exp (-J*L n)) := by
    have hDecay : Tendsto (fun n => a k j*(L n)^p*Real.exp (-L n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,← mul_assoc,mul_zero] using
        (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp hL).const_mul (a k j))
    filter_upwards [hStart k j,hStep k j,hCard k j,
      hDecay.eventually (Iio_mem_nhds zero_lt_one)] with n hn₀ hn₁ hnCard hnDecay
    let M := ENNReal.ofReal (C k j n*Real.exp (-((J+1)*L n)))
    calc
      _ ≤ μ n (B₀ k j n)+μ n (⋃ i, B₁ k j n i) := measure_union_le _ _
      _ ≤ M+∑ _ : Fin (N j n), M := add_le_add hn₀
        ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => hn₁ i i.isLt))
      _ = (1+(N j n:ℝ≥0∞))*M := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_mul,one_mul]
      _ = ENNReal.ofReal ((1+(N j n:ℝ))*(C k j n*Real.exp (-((J+1)*L n)))) := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _),
          ENNReal.ofReal_one,ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        calc
          _ = ((1+(N j n:ℝ))*C k j n)*Real.exp (-L n)*Real.exp (-J*L n) := by
            rw [show -((J+1)*L n) = -L n+(-J*L n) by ring,Real.exp_add]
            ring
          _ ≤ (a k j*(L n)^p*Real.exp (-L n))*Real.exp (-J*L n) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnCard (Real.exp_nonneg _)) (Real.exp_nonneg _)
          _ ≤ _ := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hnDecay.le (Real.exp_nonneg (-J*L n)))
  refine ⟨Bad,fun l => ⟨J,hJ,hB l.unpair.1 l.unpair.2⟩,?_⟩
  intro θ ω hθ hAvoid k
  have hAvoid' (j : ℕ) : ∀ᶠ n in atTop, ω n ∉ B₀ k j (θ n) ∪ ⋃ i, B₁ k j (θ n) i := by
    have hBadEq (n : ℕ) : Bad (Nat.pair k j) n = B₀ k j n ∪ ⋃ i, B₁ k j n i :=
      congrArg (fun l : ℕ × ℕ => B₀ l.1 l.2 n ∪ ⋃ i, B₁ l.1 l.2 n i) (Nat.unpair_pair k j)
    simpa only [hBadEq] using hAvoid (Nat.pair k j)
  refine tendsto_marked_fluctuation_of_summable_windows
    (fun j n => F k j (θ n) (ω n)) (fun j n => A k j (θ n) (ω n))
    (fun j i n => D k j i (θ n) (ω n)) (fun j n => N j (θ n)) (fun n => z k (θ n))
    (b k) (hb k) (hSum k) ?_ ?_ ?_
  · intro j
    exact (hθ.tendsto_atTop.eventually (hTel k j)).mono fun n hn => hn (ω n)
  · intro j
    filter_upwards [hAvoid' j] with n hn i hi
    refine le_of_not_gt fun h => hn (.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩))
  · intro j
    exact squeeze_zero' (.of_forall fun n => add_nonneg (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (hz k (θ n))))
      ((hAvoid' j).mono (fun n hn => add_le_add_right (le_of_not_gt fun h => hn (.inl h)) _))
      ((hSmall k j).comp hθ.tendsto_atTop)

end FixedMass
