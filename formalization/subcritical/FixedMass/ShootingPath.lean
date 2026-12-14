import FixedMass.Shooting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Joining the continuous mean on the physical intervals and the
inserted update intervals, with the shared endpoint values. -/

open Function Set
open scoped BigOperators Topology

noncomputable section
namespace FixedMass

private def unitIntervalPosition (i : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (t - i))

def joinedMeanPath (piece : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (c t : ℝ) : ℝ :=
  piece 0 c 0 + ∑ i ∈ Finset.range n, (piece i c (unitIntervalPosition i t) - piece i c 0)

theorem continuousOn_joinedMeanPath {piece : ℕ → ℝ → ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hn : 0 < n)
    (hPiece : ∀ i < n, ContinuousOn (uncurry (piece i)) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (uncurry (joinedMeanPath piece n)) (Icc a b ×ˢ (univ : Set ℝ)) := by
  have hStart (i : ℕ) (hi : i < n) : ContinuousOn (fun p : ℝ × ℝ ↦ piece i p.1 0) (Icc a b ×ˢ (univ : Set ℝ)) :=
    (hPiece i hi).comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun p hp ↦ ⟨hp.1,by simp⟩)
  have hAt (i : ℕ) (hi : i < n) : ContinuousOn (fun p : ℝ × ℝ ↦ piece i p.1 (unitIntervalPosition i p.2))
      (Icc a b ×ˢ (univ : Set ℝ)) := by
    have hPos : Continuous (fun p : ℝ × ℝ ↦ unitIntervalPosition i p.2) :=
      continuous_const.max (continuous_const.min (continuous_snd.sub continuous_const))
    exact (hPiece i hi).comp (continuous_fst.prodMk hPos).continuousOn (fun p hp ↦
      ⟨hp.1,le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  unfold joinedMeanPath uncurry
  exact (hStart 0 hn).add (continuousOn_finset_sum _ (fun i hi ↦
    (hAt i (Finset.mem_range.mp hi)).sub (hStart i (Finset.mem_range.mp hi))))

theorem joinedMeanPath_eq_piece {piece : ℕ → ℝ → ℝ → ℝ} {c : ℝ} {n : ℕ}
    (hJoin : ∀ i, i + 1 < n → piece i c 1 = piece (i + 1) c 0) {j : ℕ} (hj : j < n)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : joinedMeanPath piece n c (j + v) = piece j c v := by
  let g (i : ℕ) := piece i c (unitIntervalPosition i (j + v)) - piece i c 0
  have hPast (i : ℕ) (hi : i < j) : g i = piece (i + 1) c 0 - piece i c 0 := by
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
    have hv' : 1 ≤ (j : ℝ) + v - i := by linarith only [h,hv.1]
    simp only [g, unitIntervalPosition, min_eq_left hv', max_eq_right zero_le_one,
      hJoin i ((Nat.succ_le_of_lt hi).trans_lt hj)]
  have hFuture (i : ℕ) (hi : j < i) : g i = 0 := by
    have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast hi
    have hv' : (j : ℝ) + v - i ≤ 0 := by linarith only [h,hv.2]
    have hmin : (j : ℝ) + v - i ≤ 1 := hv'.trans zero_le_one
    simp only [g, unitIntervalPosition, min_eq_right hmin, max_eq_left hv', sub_self]
  have hNow : g j = piece j c v - piece j c 0 := by
    simp only [g, unitIntervalPosition, show (j : ℝ) + v - j = v by abel,
      min_eq_right hv.2, max_eq_right hv.1]
  have hSum (k : ℕ) (hk : k ≤ j) : (∑ i ∈ Finset.range k, g i) = piece k c 0 - piece 0 c 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk), hPast k (Nat.lt_of_succ_le hk)]
      abel
  have hTrunc (k : ℕ) (hk : j + 1 ≤ k) : (∑ i ∈ Finset.range k, g i) = ∑ i ∈ Finset.range (j + 1), g i := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with he | hlt
      · rw [he]
      · have hk' : j + 1 ≤ k := Nat.lt_succ_iff.mp hlt
        rw [Finset.sum_range_succ, ih hk', hFuture k (Nat.lt_of_succ_le hk'), add_zero]
  change piece 0 c 0 + ∑ i ∈ Finset.range n, g i = _
  rw [hTrunc n (Nat.succ_le_of_lt hj), Finset.sum_range_succ, hSum j le_rfl, hNow]
  abel

set_option maxHeartbeats 850000 in
theorem pathBarrier_joinedMeanPath_of_prefix_retreat {piece : ℕ → ℝ → ℝ → ℝ} {a b c h : ℝ} {n : ℕ}
    (hn : 0 < n) (hc : c ∈ Icc a b) (hh : 0 < h)
    (hPiece : ∀ i < n, ContinuousOn (uncurry (piece i)) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hJoin : ∀ i, i + 1 < n → piece i c 1 = piece (i + 1) c 0)
    (loss : ℕ → ℝ) (hLoss : ∀ i < n, 0 ≤ loss i) (hSum : ∑ i ∈ Finset.range n, loss i < h / 2)
    (hRetreat : ∀ i < n, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ {v w : ℝ},
      v ∈ Icc (0 : ℝ) 1 → w ∈ Icc (0 : ℝ) 1 → v ≤ w →
      (∀ t ∈ Icc 0 ((i:ℝ)+w), |joinedMeanPath piece n c t| ≤ 2*h) →
      (∀ u ∈ Icc v w, σ * piece i c u ∈ Icc (h / 2) (2 * h)) →
      σ * piece i c v - σ * piece i c w ≤ loss i) :
    PathBarrier (joinedMeanPath piece n c) n h := by
  let F := joinedMeanPath piece n c
  have hC : Continuous F := (continuousOn_joinedMeanPath hn hPiece).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hc,mem_univ _⟩)
  apply pathBarrier_of_prefix_retreat hC hh
  intro σ hσ s t hs ht hGood hInside
  have hAt (i : ℕ) (hi : i < n) : σ * piece i c (unitIntervalPosition i s) -
      σ * piece i c (unitIntervalPosition i t) ≤ loss i := by
    let v := unitIntervalPosition i s
    let w := unitIntervalPosition i t
    have hv : v ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    have hw : w ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    have hle : v ≤ w := max_le_max_left _ (min_le_min_left _ (sub_le_sub_right hs.2 _))
    rcases eq_or_lt_of_le hle with he | hlt
    · change σ * piece i c v - σ * piece i c w ≤ _
      rw [he, sub_self]
      exact hLoss i hi
    · have hS : s - i ≤ v := by
        have h : s - (i : ℝ) < 1 := by
          by_contra! hlarge
          have he : v = 1 := by simp only [v, unitIntervalPosition, min_eq_left hlarge, max_eq_right zero_le_one]
          exact (not_lt_of_ge hw.2) (he ▸ hlt)
        exact (min_eq_right h.le).symm.le.trans (le_max_right _ _)
      have hT : w ≤ t - i := by
        have h : 0 ≤ t - (i : ℝ) := by
          by_contra! hneg
          have he : w = 0 := by
            simp only [w, unitIntervalPosition, min_eq_right (hneg.le.trans zero_le_one), max_eq_left hneg.le]
          exact (not_lt_of_ge hv.1) (he ▸ hlt)
        exact max_le h (min_le_right _ _)
      have hPrefix (r : ℝ) (hr : r ∈ Icc 0 ((i:ℝ)+w)) : |joinedMeanPath piece n c r| ≤ 2*h :=
        hGood r ⟨hr.1,hr.2.trans (by linarith only [hT])⟩
      refine hRetreat i hi σ hσ hv hw hle hPrefix (fun u hu ↦ ?_)
      have hu₀ : u ∈ Icc (0 : ℝ) 1 := ⟨hv.1.trans hu.1,hu.2.trans hw.2⟩
      have huST : (i : ℝ) + u ∈ Icc s t := ⟨by linarith only [hS,hu.1],by linarith only [hT,hu.2]⟩
      rw [← joinedMeanPath_eq_piece hJoin hi hu₀]
      exact hInside _ huST
  have hEq : σ * F s - σ * F t = ∑ i ∈ Finset.range n,
      (σ * piece i c (unitIntervalPosition i s) - σ * piece i c (unitIntervalPosition i t)) := by
    dsimp only [F, joinedMeanPath]
    simp only [mul_add, Finset.mul_sum, mul_sub]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hEq]
  exact (Finset.sum_le_sum fun i hi ↦ hAt i (Finset.mem_range.mp hi)).trans_lt hSum

theorem pathBarrier_joinedMeanPath {piece : ℕ → ℝ → ℝ → ℝ} {a b c h : ℝ} {n : ℕ}
    (hn : 0 < n) (hc : c ∈ Icc a b) (hh : 0 < h)
    (hPiece : ∀ i < n, ContinuousOn (uncurry (piece i)) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hJoin : ∀ i, i + 1 < n → piece i c 1 = piece (i + 1) c 0)
    (loss : ℕ → ℝ) (hLoss : ∀ i < n, 0 ≤ loss i) (hSum : ∑ i ∈ Finset.range n, loss i < h / 2)
    (hRetreat : ∀ i < n, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ {v w : ℝ},
      v ∈ Icc (0 : ℝ) 1 → w ∈ Icc (0 : ℝ) 1 → v ≤ w →
      (∀ u ∈ Icc v w, σ * piece i c u ∈ Icc (h / 2) (2 * h)) →
      σ * piece i c v - σ * piece i c w ≤ loss i) :
    PathBarrier (joinedMeanPath piece n c) n h :=
  pathBarrier_joinedMeanPath_of_prefix_retreat hn hc hh hPiece hJoin loss hLoss hSum
    (fun i hi σ hσ {_ _} hv hw hvw _ hBand ↦ hRetreat i hi σ hσ hv hw hvw hBand)


theorem signed_mean_retreat_nonpos_of_drift {f : ℝ → ℝ} {a b h K σ : ℝ} (hab : a ≤ b)
    (hK : K ≤ h) (hσ : σ = 1 ∨ σ = -1) (hf : ContinuousOn f (Icc a b))
    (hDifferentiable : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hDrift : ∀ t ∈ Ioo a b, |deriv f t - 2 * f t| ≤ K)
    (hBand : ∀ t ∈ Icc a b, h / 2 ≤ σ * f t) : σ * f a - σ * f b ≤ 0 := by
  let g (t : ℝ) := σ * f t
  have hg (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g (σ * deriv f t) t :=
    (hDifferentiable t ht).hasDerivAt.const_mul σ
  have hMono : MonotoneOn g (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (continuousOn_const.mul hf) (fun t ht ↦ by rw [interior_Icc] at ht; exact (hg t ht).differentiableAt.differentiableWithinAt)
    (by
      intro t ht
      rw [interior_Icc] at ht
      rw [(hg t ht).deriv]
      have h := hBand t ⟨ht.1.le,ht.2.le⟩
      have hE := abs_le.mp (hDrift t ht)
      rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] at h ⊢ <;> linarith)
  exact sub_nonpos.mpr (hMono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab)

set_option maxHeartbeats 850000 in
theorem exists_tuned_parameter_of_prefix_good_joined_pieces {piece : ℕ → ℝ → ℝ → ℝ} {a b h : ℝ} {n : ℕ}
    (hn : 0 < n) (hab : a ≤ b) (hh : 0 < h)
    (hPiece : ∀ i < n, ContinuousOn (uncurry (piece i)) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hJoin : ∀ c ∈ Icc a b, ∀ i, i + 1 < n → piece i c 1 = piece (i + 1) c 0)
    (hleft : h < piece 0 a 0) (hright : piece 0 b 0 < -h)
    (loss : ℕ → ℝ) (hLoss : ∀ i < n, 0 ≤ loss i) (hSum : ∑ i ∈ Finset.range n, loss i < h / 2)
    (hRetreat : ∀ c ∈ Icc a b, ∀ i < n, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ {v w : ℝ},
      v ∈ Icc (0 : ℝ) 1 → w ∈ Icc (0 : ℝ) 1 → v ≤ w →
      (∀ t ∈ Icc 0 ((i:ℝ)+w), |joinedMeanPath piece n c t| ≤ 2*h) →
      (∀ u ∈ Icc v w, σ * piece i c u ∈ Icc (h / 2) (2 * h)) →
      σ * piece i c v - σ * piece i c w ≤ loss i) :
    ∃ c ∈ Icc a b, piece (n - 1) c 1 = 0 ∧ ∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1, |piece i c t| < h := by
  let F := joinedMeanPath piece n
  have hCont : ContinuousOn (uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) n) :=
    (continuousOn_joinedMeanPath hn hPiece).mono (prod_mono_right (subset_univ _))
  have hZero (c : ℝ) (hc : c ∈ Icc a b) : F c 0 = piece 0 c 0 := by
    simpa only [Nat.cast_zero, zero_add] using joinedMeanPath_eq_piece (hJoin c hc) hn (by simp : (0 : ℝ) ∈ Icc 0 1)
  have hL : h < F a 0 := by rwa [hZero a ⟨le_rfl,hab⟩]
  have hR : F b 0 < -h := by rwa [hZero b ⟨hab,le_rfl⟩]
  obtain ⟨c,hc,hEnd,hBD⟩ := exists_tuned_parameter_of_continuousOn hh (Nat.cast_nonneg n) hab hCont hL hR
    (fun c hc ↦ pathBarrier_joinedMeanPath_of_prefix_retreat hn hc hh hPiece (hJoin c hc) loss hLoss hSum (hRetreat c hc))
  refine ⟨c,hc,?_,?_⟩
  · have hh' : n - 1 < n := by omega
    have hTime : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (show n - 1 + 1 = n by omega)
    rw [← joinedMeanPath_eq_piece (hJoin c hc) hh' (by simp : (1 : ℝ) ∈ Icc 0 1), hTime]
    exact hEnd
  · intro i hi t ht
    rw [← joinedMeanPath_eq_piece (hJoin c hc) hi ht]
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    exact hBD _ ⟨add_nonneg (Nat.cast_nonneg i) ht.1,by linarith only [hi',ht.2]⟩

theorem exists_tuned_parameter_of_joined_pieces {piece : ℕ → ℝ → ℝ → ℝ} {a b h : ℝ} {n : ℕ}
    (hn : 0 < n) (hab : a ≤ b) (hh : 0 < h)
    (hPiece : ∀ i < n, ContinuousOn (uncurry (piece i)) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hJoin : ∀ c ∈ Icc a b, ∀ i, i + 1 < n → piece i c 1 = piece (i + 1) c 0)
    (hleft : h < piece 0 a 0) (hright : piece 0 b 0 < -h)
    (loss : ℕ → ℝ) (hLoss : ∀ i < n, 0 ≤ loss i) (hSum : ∑ i ∈ Finset.range n, loss i < h / 2)
    (hRetreat : ∀ c ∈ Icc a b, ∀ i < n, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ {v w : ℝ},
      v ∈ Icc (0 : ℝ) 1 → w ∈ Icc (0 : ℝ) 1 → v ≤ w →
      (∀ u ∈ Icc v w, σ * piece i c u ∈ Icc (h / 2) (2 * h)) →
      σ * piece i c v - σ * piece i c w ≤ loss i) :
    ∃ c ∈ Icc a b, piece (n - 1) c 1 = 0 ∧ ∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1, |piece i c t| < h :=
  exists_tuned_parameter_of_prefix_good_joined_pieces hn hab hh hPiece hJoin hleft hright loss hLoss hSum
    (fun c hc i hi σ hσ {_ _} hv hw hvw _ hBand ↦ hRetreat c hc i hi σ hσ hv hw hvw hBand)


end FixedMass
