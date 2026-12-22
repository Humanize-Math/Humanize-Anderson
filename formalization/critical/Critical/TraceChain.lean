import Critical.Interpolated
import Critical.CellBudget
import Critical.UnitLevel
import Critical.FinalTrace
import Critical.ScreenCount

/-! §6. Starting from the random clipped stages, sum the per-level
relative and additive errors backwards. The first stage need not coincide
with the actual resolvent on the exceptional clipping set. -/
noncomputable section
namespace Critical
open MeasureTheory
set_option maxHeartbeats 900000

structure TraceChain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℝ) (N cap : ℝ) where
  k : ℕ
  cells : ℕ → ℕ
  level : ∀ i, UnitLevel μ (cells i)
  bad : Set Ω
  measurable : MeasurableSet bad
  rare : μ.real bad ≤ Real.exp (-180*N)
  initial : ∀ᵐ ω ∂μ, ω ∉ bad → T ω = (level 0).Y N (fun _ => false) ω
  join : ∀ i < k, ∀ᵐ ω ∂μ, (level i).R (fun _ => true) ω = (level (i+1)).R (fun _ => false) ω
  H : ℝ
  D : ℝ
  hH : 81 ≤ H
  hD : 1 ≤ D
  δ : ℝ
  B : ℝ
  aux : 0 < δ ∧ 0 ≤ B
  prefactor : GapCount.constant δ B ScreenCount.traceConstant ≤ H
  spectrum : ∀ᵐ ω ∂μ, Nonempty (ScreenCount.Data
    ((level k).v (fun _ => false) ω) ((level k).e (fun _ => false) ω) D δ B)
  a : ℕ → ℝ
  r : ℕ → ℝ
  pos : ∀ i < k, 0 ≤ a i
  pos' : ∀ i < k, 0 ≤ r i
  small : ∑ i ∈ Finset.range k, a i ≤ 1/2
  total : 2 * (1 + FinalTrace.cost N H D + ∑ i ∈ Finset.range k, r i) ≤ cap
  budget : ∀ i < k, ∀ t ∈ Set.Icc (0:ℝ) 1,
    Nonempty (SiteEstimate (traceMean μ ((level i).Y N))
      (siteMean μ (level i).R) t (a i) (r i))

namespace TraceChain
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → ℝ} {N cap : ℝ}
    (h : TraceChain μ T N cap)

abbrev Y (i : ℕ) := (h.level i).Y N

private def tail (k : ℕ) (a : ℕ → ℝ) (i : ℕ) := ∑ j ∈ Finset.Ico i k, a j

private theorem anti {k : ℕ} {a : ℕ → ℝ} (ha : ∀ i < k, 0 ≤ a i) :
    Antitone (tail k a) := by
  intro i j hij
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x hx _ => ha x (Finset.mem_Ico.mp hx).2)
  intro x hx
  exact Finset.mem_Ico.mpr ⟨hij.trans (Finset.mem_Ico.mp hx).1,(Finset.mem_Ico.mp hx).2⟩

private theorem diff {k i : ℕ} (a : ℕ → ℝ) (hi : i < k) :
    tail k a i - tail k a (i+1) = a i := by
  unfold tail
  rw [Finset.sum_eq_sum_Ico_succ_bot hi a]
  ring

theorem clip_cost (hN : 1 ≤ N) (p : ℝ) (hr : p ≤ Real.exp (-180*N)) :
    p * LowProject.rank N ≤ 1 := by
  have hn : 0 ≤ LowProject.rank N := Nat.cast_nonneg _
  refine (mul_le_mul hr (LowProject.rank_bound hN) hn (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, mul_comm (Real.exp _) (81:ℝ), mul_assoc, ← Real.exp_add,
      show -180*N+80*N = -(100*N) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (100*N)])

variable [IsProbabilityMeasure μ]

theorem start (hN : 1 ≤ N) (hi : Integrable T μ) (hr : ∀ x, T x ≤ LowProject.rank N) :
    (∫ x, T x ∂μ) ≤ traceMean μ (h.Y 0) (fun _ => false) := by
  let Z := h.Y 0 (fun _ => false)
  let U := h.bad.indicator (fun _ => LowProject.rank N)
  have hz : Integrable Z μ := (h.level 0).integrable N _
  have hu : Integrable U μ := (integrable_const _).indicator h.measurable
  have hh : T ≤ᵐ[μ] U + Z := by
    filter_upwards [h.initial] with x he
    have hn := (h.level 0).nonnegative N (fun _ => false) x
    change T x ≤ U x + Z x
    by_cases hx : x ∈ h.bad
    · rw [show U x = LowProject.rank N from Set.indicator_of_mem hx _]
      exact (hr x).trans (le_add_of_nonneg_right hn)
    · rw [show U x = 0 from Set.indicator_of_not_mem hx _,zero_add]
      exact (he hx).le
  refine (integral_mono_ae hi (hu.add hz) hh).trans ?_
  change (∫ x, U x + Z x ∂μ) ≤ _
  rw [integral_add hu hz]
  unfold traceMean U
  rw [integral_indicator_const _ h.measurable,smul_eq_mul]
  exact add_le_add (clip_cost hN _ h.rare) le_rfl

theorem finish (hN : 1 ≤ N) :
    traceMean μ (h.Y h.k) (fun _ => false) ≤ 1 + FinalTrace.cost N h.H h.D := by
  refine add_le_add le_rfl ?_
  have hH := h.hH
  have hb : h.Y h.k (fun _ => false) ≤ᵐ[μ] fun _ => FinalTrace.cost N h.H h.D := by
    filter_upwards [h.spectrum] with ω hω
    let v := (h.level h.k).v (fun _ => false) ω
    exact FinalTrace.bound hN (by linarith) h.hD (LowProject.weight_range N v)
      (fun J => (LowProject.weight_sum N v J).trans ((LowProject.rank_bound hN).trans
        (mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le)))
      (fun u hu J hJ => (hω.some.count h.hD h.aux.1 h.aux.2 u hu J hJ).trans
        (mul_le_mul_of_nonneg_right h.prefactor (sq_nonneg _)))
  simpa using integral_mono_ae ((h.level h.k).integrable N _) (integrable_const _) hb

def stages (hN : 1 ≤ N) {s : ℝ} (hs : s ≤ traceMean μ (h.Y 0) (fun _ => false)) :
    Interpolation s cap where
  k := h.k
  cells := h.cells
  F i := traceMean μ (h.Y i)
  A := tail h.k h.a
  E := tail h.k h.r
  M := 1 + FinalTrace.cost N h.H h.D
  initial := hs
  finish := h.finish hN
  nonnegative := by
    have hh : 0 ≤ h.H := by linarith only [h.hH]
    have hn : 0 ≤ N := by linarith
    unfold FinalTrace.cost
    positivity
  total := by simpa [tail,Nat.Ico_zero_eq_range] using h.total
  small := by simpa [tail,Nat.Ico_zero_eq_range] using h.small
  anti := anti h.pos
  anti' := anti h.pos'
  pos _ := Finset.sum_nonneg fun j hj => h.pos j (Finset.mem_Ico.mp hj).2
  pos' _ := Finset.sum_nonneg fun j hj => h.pos' j (Finset.mem_Ico.mp hj).2
  join i h' := congrArg (1 + ·) (integral_congr_ae ((h.join i h').mono
    fun ω hω => (h.level i).congr N (h.level (i+1)) _ _ ω hω))
  insertion i h' t ht := by
    rw [diff h.a h',diff h.r h']
    refine le_trans ?_ (h.budget i h' t ht).some.bound
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ((h.level i).change N j x) (Cells.weight_nonneg x ht)

def interpolation (hN : 1 ≤ N) (hi : Integrable T μ) (hr : ∀ x, T x ≤ LowProject.rank N) :
    Interpolation (∫ x, T x ∂μ) cap :=
  h.stages hN (h.start hN hi hr)

theorem uniform (hN : 1 ≤ N) (i : ℕ) (hi : i < h.k) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Cells.mean (traceMean μ (h.Y i)) t ≤ cap := by
  let p := h.stages hN le_rfl
  refine le_trans ?_ p.total
  refine Insertion.trace_uniform p.k (fun j => Cells.mean (p.F j))
    (fun j => Cells.slope (p.F j)) p.A p.E p.nonnegative p.small p.anti p.anti'
    p.pos p.pos' ?_ ?_ (fun _ _ x _ => Cells.mean_derivative _ x) ?_ i hi t ht
  · exact (Cells.zero (p.F p.k)).le.trans p.finish
  · intro j hj
    exact (Cells.one (p.F j)).trans ((p.join j hj).trans (Cells.zero (p.F (j+1))).symm)
  · intro j hj x hx
    exact (Cells.slope_bound _ hx).trans (p.insertion j hj x hx)

end TraceChain
end Critical
