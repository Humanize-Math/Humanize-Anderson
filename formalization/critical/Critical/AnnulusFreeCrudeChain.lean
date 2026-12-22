import Critical.SpatialFourthZone

noncomputable section
namespace Critical.Shield.Spatial.Gate
open PAM4D FixedMass Set
open scoped FixedMass ContinuousMap
local instance crudeChainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
variable {x : UnitTorus} {k J : ℕ} {D q₀ q : ℝ} {a : ℕ → ℝ} {F : ℕ → C(UnitTorus,ℝ)}

theorem zone_length_mono {m n j : ℕ} (hmn : m ≤ n) :
    zone F a D q m j ⊆ zone F a D q n j := by
  induction m generalizing n j with
  | zero => rw [zone]; exact Set.empty_subset _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro x hx
      rw [zone,Set.mem_setOf] at hx ⊢
      exact fun he i hi hq y hy => ih (Nat.le_of_succ_le_succ hmn) (hx he i hi hq y hy)

/-- If crossing a large time gap leaves at most m levels,
an initial chain of n small-gap levels adds at most n to that bound. -/
theorem zone_block (hu : ∀ i j, i < j → j < k → a i ≤ a j)
    {j m n : ℕ} (hj : j < k) (hx : x ∈ zone F a D q₀ n j)
    (hdrop : ∀ i < j, q₀*a i < a j → zone F a D q m i = Set.univ) :
    x ∈ zone F a D q (m+n) j := by
  induction n generalizing j x with
  | zero => simp [zone] at hx
  | succ n ih =>
    rw [zone,Set.mem_setOf] at hx
    rw [←Nat.add_assoc,zone,Set.mem_setOf]
    intro he i hi _ y hy
    by_cases h : a j ≤ q₀*a i
    · exact ih (hi.trans hj) (hx he i hi h y hy)
        (fun l hl hh => hdrop l (hl.trans hi) (hh.trans_le (hu i j hi hj)))
    apply zone_length_mono (Nat.le_add_right m n)
    rw [hdrop i hi (lt_of_not_ge h)]
    exact Set.mem_univ _

theorem Sparse.zone_full (h : Sparse F a k J D q₀)
    (hq : 1 ≤ q₀) (hD : 0 ≤ D) (ha : ∀ i < k, 0 ≤ a i)
    (hu : ∀ i j, i < j → j < k → a i ≤ a j)
    {τ : ℝ} (hl : ∀ i < k, τ ≤ a i)
    {L j : ℕ} (hj : j < k) (ht : a j < q₀^L * τ) :
    zone F a D q ((J+1)*L) j = Set.univ := by
  induction L generalizing j with
  | zero =>
    rw [pow_zero,one_mul] at ht
    exact False.elim ((not_lt_of_ge (hl j hj)) ht)
  | succ L ih =>
    rw [Nat.mul_succ]
    refine Set.eq_univ_of_forall fun x => zone_block (q₀:=q₀) hu hj ?_ ?_
    · rw [h.closed hq hD ha hu hj]
      exact Set.mem_univ _
    intro i hi hdrop
    rw [pow_succ',mul_assoc] at ht
    exact ih (hi.trans hj) (lt_of_mul_lt_mul_left (hdrop.trans ht) (zero_le_one.trans hq))

end Critical.Shield.Spatial.Gate
