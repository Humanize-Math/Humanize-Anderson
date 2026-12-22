import Critical.AlarmBridgePull
import Critical.LinearLifts

/-! Polynomial subdivision of the fast line. The selected zero-mean
mass is inherited by every part of the subdivision, so there is no
mass reset at an internal vertex. -/
noncomputable section
namespace Critical.LinearFlow
open Filter Set Secant Coordinates
open scoped NNReal
set_option maxHeartbeats 330000

namespace GridLine
variable {K N y δ κ : ℝ} {a : Kinetic} {i k : ℕ} {t : ℝ}

/-- The length assigned to each piece is the same on both lines. -/
def count (N : ℝ) := ⌈N^4⌉₊
def part (k : ℕ) := (k:ℝ)⁻¹
def segmentAt (k i : ℕ) (t : ℝ) := (i+t) * part k
def node (k i : ℕ) := segmentAt k i 0

theorem size (hn : 2 ≤ N) (hk : 1 ≤ K) :
    0 < count N ∧ (count N : ℝ) ≤ K*N^5 := by
  have hp : 0 < N := by linarith
  have h₁ : 1 ≤ N^4 := one_le_pow₀ (by linarith)
  have h₂ : 2*N^4 ≤ N^5 := by
    rw [pow_succ' N 4]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  exact ⟨Nat.ceil_pos.mpr (by positivity), (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ N^4)).le.trans (by
      linarith only [h₁,h₂,le_mul_of_one_le_left (show 0 ≤ N^5 by positivity) hk])⟩

theorem segment_mem (hi : i < k) : MapsTo (segmentAt k i) (Icc 0 1) (Icc 0 1) := by
  intro t ht
  have h : (0:ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have he : (i:ℝ) + 1 ≤ k := by exact_mod_cast hi
  rw [segmentAt,part,← div_eq_mul_inv]
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ht.1) h.le,
    (div_le_one h).mpr ((add_le_add_left ht.2 _).trans he)⟩

theorem segment_cont (i k : ℕ) : Continuous (segmentAt k i) := by unfold segmentAt; fun_prop

theorem segment_lip (hk : 0 < k) (i : ℕ) (t u : ℝ) :
    |segmentAt k i t - segmentAt k i u| ≤ |t-u| := by
  have h : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [segmentAt,segmentAt,← sub_mul,add_sub_add_left_eq_sub,abs_mul,part,abs_of_nonneg
    (show 0 ≤ (k:ℝ)⁻¹ from inv_nonneg.mpr (Nat.cast_nonneg k))]
  exact mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ h)

theorem right (k i : ℕ) : segmentAt k i 1 = node k (i+1) := by
  simp [node,segmentAt]

theorem left (k : ℕ) : node k 0 = 0 := by simp [node,segmentAt]

theorem last (hk : 0 < k) : node k k = 1 := by
  simp [node,segmentAt,part,hk.ne']

theorem assemble {l r : ℝ} {F : ℝ → ℝ → ℝ} (h : Mass.Surface F l r)
    (hk : 0 < k) (hc : (k : ℝ) ≤ K*N^5)
    (M : ℝ → ℝ → Fast) (c : ℝ → ℝ)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo l r ∧ Mass.Reaches h.p t (c t))
    (m : Kinetic)
    (hd : ∀ i < k, ∃ f : ℝ → Fast,
      (∀ t ∈ Icc (0:ℝ) 1, f t = M (segmentAt k i t) (c (segmentAt k i t))) ∧
      Tangents f (part k • normalize N y a) m (part k * weight N y a) K N δ) :
    Line (M 0 (c 0)) (M 1 (c 1)) m y a K N δ κ := by
  let u (i : ℕ) := M (node k i) (c (node k i))
  refine ⟨k,u,fun _ => part k,by simp [u,left],by simp [u,last hk],hc,?_,?_⟩
  · simp [part,Finset.sum_const,Finset.card_range,nsmul_eq_mul,hk.ne']
  intro i hi
  have hm := segment_mem hi
  let v := h.pullback (segment_cont i k) hm (segment_lip hk i)
  have he {t : ℝ} (ht : t ∈ Icc 0 1) {x : ℝ} (hx : x ∈ Icc l r)
      (hx' : Mass.Reaches v.p t x) : x = c (segmentAt k i t) :=
    h.unique (hm ht) hx (Ioo_subset_Icc_self (hz _ (hm ht)).1) hx' (hz _ (hm ht)).2
  refine ⟨by unfold part; positivity,l,r,F ∘ segmentAt k i,
    fun t => M (segmentAt k i t),v,?_,?_,?_⟩
  · intro x hx hx'
    rw [he (left_mem_Icc.mpr zero_le_one) hx hx']
    change ‖u i-u i‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  · intro x hx hx'
    rw [he (right_mem_Icc.mpr zero_le_one) hx hx',right]
    change ‖u (i+1)-M (segmentAt k i 1) (c (node k (i+1)))‖ ≤ _
    rw [right]
    change ‖u (i+1)-u (i+1)‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  intro d _ hd'
  obtain ⟨f,hf,hg⟩ := hd i hi
  refine ⟨f,fun t ht => ?_,hg⟩
  rw [hf t ht,he ht (Ioo_subset_Icc_self (hd' t ht).1) (hd' t ht).2]

end GridLine
end Critical.LinearFlow

