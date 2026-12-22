import Critical.SpatialFourthRestricted

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthZoneFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthZoneProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
namespace Gate
open Method.MeanPath
variable {x : UnitTorus} {R w s t τ n A B C D M T : ℝ} {u : UnitTorusL2}


open scoped ContinuousMap
variable {k J : ℕ} {D q₀ : ℝ} {a : ℕ → ℝ} {F : ℕ → C(UnitTorus,ℝ)}

/-- The absence of a chain with n active levels terminating at (j,x).
The expanded spatial radius is strict to ensure the sets are closed. -/
def zone (F : ℕ → C(UnitTorus,ℝ)) (a : ℕ → ℝ) (D q₀ : ℝ) :
    ℕ → ℕ → Set UnitTorus
  | 0, _ => ∅
  | n+1, j => {x | F j x ≠ 0 → ∀ i < j, a j ≤ q₀ * a i →
      ∀ y, dist y x < D*Real.sqrt (a j) → y ∈ zone F a D q₀ n i}

theorem zone_closed (F : ℕ → C(UnitTorus,ℝ)) (a : ℕ → ℝ) (D q₀ : ℝ) (n j : ℕ) :
    IsClosed (zone F a D q₀ n j) := by
  cases n with
  | zero => rw [zone]; exact isClosed_empty
  | succ n =>
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    simp only [Set.mem_compl_iff,zone,Set.mem_setOf] at hx
    push_neg at hx
    obtain ⟨hx,i,hi,ha,y,hy,hu⟩ := hx
    have hc : Continuous (fun z => dist y z) := continuous_const.dist continuous_id
    filter_upwards [((F j).continuous.continuousAt.eventually (eventually_ne_nhds hx)),
      (hc.continuousAt (x:=x)).eventually (gt_mem_nhds hy)] with z hz hv
    exact fun hh => hu (hh hz i hi ha y hv)

def Sparse (F : ℕ → C(UnitTorus,ℝ)) (a : ℕ → ℝ) (k J : ℕ) (D q₀ : ℝ) : Prop :=
  ∀ j < k, ∀ x : UnitTorus, ∃ t : Finset ℕ, t.card ≤ J ∧ ∀ i ≤ j,
    a j ≤ q₀^(J+1) * a i → ∀ y, dist y x ≤ (↑(J+1:ℕ):ℝ)*D*Real.sqrt (a j) →
      F i y ≠ 0 → i ∈ t

theorem chain (hq : 1 ≤ q₀) (hD : 0 ≤ D) (ha : ∀ i < k, 0 ≤ a i)
    (hu : ∀ i j, i < j → j < k → a i ≤ a j) {j n : ℕ} (hj : j < k)
    (hx : x ∉ zone F a D q₀ n j) :
    ∃ t : Finset ℕ, n ≤ t.card ∧ ∀ i ∈ t, i ≤ j ∧ a j ≤ q₀^n * a i ∧
      ∃ y, dist y x ≤ (n:ℝ)*D*Real.sqrt (a j) ∧ F i y ≠ 0 := by
  classical
  have hl := zero_le_one.trans hq
  induction n generalizing x j with
  | zero => exact ⟨∅,Nat.zero_le _,by simp⟩
  | succ n ih =>
    rw [zone,Set.mem_setOf] at hx
    push_neg at hx
    obtain ⟨hx,i,hi,he,y,hy,hz⟩ := hx
    obtain ⟨t,ht,ht'⟩ := ih (hi.trans hj) hz
    have hn : j ∉ t := fun h => (not_le.mpr hi) (ht' j h).1
    refine ⟨insert j t,by simpa [hn] using ht,?_⟩
    intro l hl'
    rcases Finset.mem_insert.mp hl' with rfl|h
    · exact ⟨le_rfl, le_mul_of_one_le_left (ha _ hj) (one_le_pow₀ hq),
        x,by rw [dist_self]; positivity,hx⟩
    obtain ⟨h₁,h₂,u,hd,hf⟩ := ht' l h
    refine ⟨h₁.trans hi.le, he.trans ?_,u,(dist_triangle u y x).trans ?_,hf⟩
    · exact (mul_le_mul_of_nonneg_left h₂ hl).trans_eq (by rw [pow_succ]; ring)
    · have h₃ := Real.sqrt_le_sqrt (hu i j hi hj)
      refine (add_le_add (hd.trans (mul_le_mul_of_nonneg_left h₃
        (by positivity : 0 ≤ (n:ℝ)*D))) hy.le).trans_eq ?_
      push_cast
      ring

theorem Sparse.closed (h : Sparse F a k J D q₀)
    (hq : 1 ≤ q₀) (hD : 0 ≤ D) (ha : ∀ i < k, 0 ≤ a i)
    (hu : ∀ i j, i < j → j < k → a i ≤ a j) {j : ℕ} (hj : j < k) :
    zone F a D q₀ (J+1) j = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_contra hn
  obtain ⟨t,ht,ht'⟩ := h j hj x
  obtain ⟨s,hs,hs'⟩ := chain hq hD ha hu hj hn
  have he : s ⊆ t := by
    intro i hi
    obtain ⟨hi',he,y,hy,hf⟩ := hs' i hi
    exact ht' i hi' he y hy hf
  exact Nat.not_succ_le_self J ((hs.trans (Finset.card_le_card he)).trans ht)

end Gate
end Critical.Shield.Spatial
