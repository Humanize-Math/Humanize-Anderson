import Critical.JointCrowdCost

/-! A dyadic index increases towards smaller radii. For every
nonempty finer list one conditioning step removes its coarsest
separated neighbour. No estimate for a single scale is needed. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}


open Method.Cloud Set
variable {E : ℕ → Set Z} {h : ℕ} {S : Finset ℕ} [IsProbabilityMeasure μ]

def Nested (μ : Measure Z) (E : ℕ → Set Z) (S : Finset ℕ) (h : ℕ) (A ε : ℝ) :=
  ∀ i ∈ S, ∀ t ⊆ S, t.Nonempty → (∀ j ∈ t, i+h < j) →
    μ.real (E i ∩ Method.Cloud.simultaneous E t) ≤ A*μ.real (Method.Cloud.simultaneous E t) + ε

theorem Nested.sequence (hc : Nested μ E S h A ε)
    (ha : 0 ≤ A) (ha' : A ≤ 1) (he : 0 ≤ ε) (k : ℕ)
    (t : Finset ℕ) (ht : t ⊆ S) (hk : t.card = k+1) (hg : gaps h t) :
    μ.real (Method.Cloud.simultaneous E t) ≤ A^k + k*ε := by
  induction k generalizing t with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,add_zero]
    simpa using (measureReal_mono (μ := μ) (subset_univ (Method.Cloud.simultaneous E t)))
  | succ k ih =>
    have hn := Finset.card_pos.mp (show 0 < t.card by omega)
    let i := t.min' hn
    have hi : i ∈ t := t.min'_mem hn
    let u := t.erase i
    have hu : u ⊆ t := Finset.erase_subset _ _
    have hu' : Insert.insert i u = t := Finset.insert_erase hi
    have hcard : u.card = k+1 := by rw [Finset.card_erase_of_mem hi,hk,Nat.add_sub_cancel]
    have hj (j) (hj : j ∈ u) : i+h < j :=
      hg _ hi _ (hu hj) (lt_of_le_of_ne (t.min'_le j (hu hj)) (Finset.mem_erase.mp hj).1.symm)
    have step := hc i (ht hi) u (hu.trans ht) (Finset.card_pos.mp (by omega)) hj
    have hsub := ih u (hu.trans ht) hcard (hg.mono hu)
    have heq : Method.Cloud.simultaneous E t = E i ∩ Method.Cloud.simultaneous E u :=
      (congrArg (Method.Cloud.simultaneous E) hu'.symm).trans (Finset.set_biInter_insert _ _ _)
    rw [heq,pow_succ,Nat.cast_succ]
    exact step.trans ((add_le_add (mul_le_mul_of_nonneg_left hsub ha) le_rfl).trans
      (by linarith only [mul_le_mul_of_nonneg_right ha' (show 0 ≤ (k:ℝ)*ε by positivity)]))

open Classical in
def many (E : ℕ → Set Z) (S : Finset ℕ) (h k : ℕ) : Set Z :=
  {z | (h+1)*(k+1) ≤ (S.filter (fun i => z ∈ E i)).card}

theorem Nested.price (hc : Nested μ E S h A ε)
    (ha : 0 ≤ A) (ha' : A ≤ 1) (he : 0 ≤ ε) (k : ℕ) :
    μ.real (many E S h k) ≤ 2^S.card * (A^k + k*ε) := by
  classical
  let B (t : Finset ℕ) := {z | t.card = k+1 ∧ gaps h t ∧ z ∈ Method.Cloud.simultaneous E t}
  have hh : many E S h k ⊆ ⋃ t ∈ S.powerset, B t := by
    intro z hz
    obtain ⟨t,ht,ht',hg⟩ := spaced h (k+1) (S.filter (fun i => z ∈ E i)) hz
    exact mem_iUnion₂.mpr ⟨t,Finset.mem_powerset.mpr (ht.trans (Finset.filter_subset _ _)),
      ht',hg,mem_iInter₂.mpr (fun i hi => (Finset.mem_filter.mp (ht hi)).2)⟩
  refine (measureReal_mono hh).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => A^k+k*ε) ?_).trans_eq ?_
  · intro t ht
    rcases (B t).eq_empty_or_nonempty with h₀|⟨z,hz⟩
    · rw [h₀,measureReal_empty]; positivity
    exact (measureReal_mono (show B t ⊆ Method.Cloud.simultaneous E t from fun _ h => h.2.2)).trans
      (hc.sequence ha ha' he k t (Finset.mem_powerset.mp ht) hz.1 hz.2.1)
  · rw [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end Critical.Shield.Spatial
