import Critical.JointListPrice

/-! A union bound over J labelled cells, with no product over the
other cell choices. This lets one first fix the number J, then choose
any polynomial size for the local observation window. -/
noncomputable section
namespace Critical.Shield.Method.Cloud
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass Topology
open Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {β N τ A E : ℝ} {s : Setup β}
  (r : Mesh s N τ)
  (V : ∀ j, Finset (Fin (r.tiles j).n))
  (Y : ∀ j, Fin (r.tiles j).n → Set Z)
  (k J : ℕ)

def liveLevels (z : Z) :=
  (Finset.range k).filter (fun j => ∃ u ∈ V j, z ∈ Y j u)



abbrev Pick := (j : Fin k) × {u // u ∈ V j}

theorem price_union (hE : 0 ≤ E)
    (hc : ∀ j < k, ((V j).card:ℝ) ≤ A)
    (hp : ∀ (u : ∀ j, Fin (r.tiles j).n) (t : Finset ℕ), (∀ j ∈ t, j < k) →
      J ≤ t.card → μ.real (simultaneous (fun j => Y j (u j)) t) ≤ E) :
    μ.real {z | J ≤ (liveLevels r V Y k z).card} ≤ ((k:ℝ)*A)^J*E := by
  let level (p : Pick r V k) := p.1.val
  let cells (v : Fin J → Pick r V k) := Finset.univ.image (level ∘ v)
  let acts (p : Pick r V k) := Y p.1.val p.2.val
  let event (v : Fin J → Pick r V k) := {z | J ≤ (cells v).card ∧ ∀ b, z ∈ acts (v b)}
  have sub : {z | J ≤ (liveLevels r V Y k z).card} ⊆ ⋃ v, event v := by
    intro z hz
    let t := liveLevels r V Y k z
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin J) (β := t)
      (by rw [Fintype.card_fin,Fintype.card_coe]; exact hz)
    have h (b) := Finset.mem_filter.mp (f b).property
    choose i hi he using fun b => (h b).2
    let v (b) : Pick r V k :=
      ⟨⟨(f b).val, Finset.mem_range.mp (h b).1⟩,i b,hi b⟩
    refine Set.mem_iUnion.mpr ⟨v,?_,he⟩
    have hh : Function.Injective (level ∘ v) :=
      fun b c h => f.injective (Subtype.ext h)
    unfold cells
    rw [Finset.card_image_of_injective _ hh,Finset.card_univ,Fintype.card_fin]
  have cost (v : Fin J → Pick r V k) : μ.real (event v) ≤ E := by
    by_cases h : J ≤ (cells v).card
    · have h₀ (j : ℕ) : ∃ i : Fin (r.tiles j).n, ∀ z ∈ event v,
          j ∈ cells v → z ∈ Y j i := by
        by_cases hj : j ∈ cells v
        · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
          exact ⟨(v b).2.val,fun _ hz _ => hz.2 b⟩
        exact ⟨(r.tiles j).label 0,fun _ _ h' => (hj h').elim⟩
      choose u hu using h₀
      have h₁ (j : ℕ) (hj : j ∈ cells v) : j < k := by
        obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
        exact (v b).1.isLt
      exact (measureReal_mono (fun z hz => Set.mem_iInter₂.mpr
        (fun j hj => hu j z hz hj))).trans (hp u (cells v) h₁ h)
    rw [show event v = ∅ from Set.eq_empty_of_subset_empty (fun _ hz => (h hz.1).elim),
      measureReal_empty]
    exact hE
  have count : (Fintype.card (Pick r V k):ℝ) ≤ (k:ℝ)*A := by
    unfold Pick
    rw [Fintype.card_sigma,Nat.cast_sum]
    simp only [Fintype.card_coe]
    exact (Finset.sum_le_sum (fun j _ => hc (j : Fin k).val j.isLt)).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun v _ => cost v)).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) count J) hE

end Critical.Shield.Method.Cloud

namespace Critical.Shield.Method.Cloud
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass Topology
open Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {β N τ R A E : ℝ} {s : Setup β}
  (r : Mesh s N τ)
  (Y : ∀ j, Fin (r.tiles j).n → Set Z)
  (k J : ℕ)

def neighborhood (R : ℝ) (x : UnitTorus) (j : ℕ) :=
  Finset.univ.filter (fun u => x ∈ Metric.ball ((r.tiles j).center u) (R*Real.sqrt (r.t (j+1))))

def scattered (R : ℝ) (J : ℕ) (z : Z) :=
  ∀ k < r.k, ∀ u, (liveLevels r (neighborhood r R ((r.tiles k).center u)) Y k z).card ≤ J

theorem scattering (hr : 0 < R) (hE : 0 ≤ E)
    (hc : ∀ j < r.k, ((r.tiles j).n:ℝ) ≤ A)
    (hp : ∀ (u : ∀ j, Fin (r.tiles j).n) (t : Finset ℕ), (∀ j ∈ t, j+1 < r.k) →
      J ≤ t.card → μ.real (simultaneous (fun j => Y j (u j)) t) ≤ E) :
    μ.real {z | ¬ scattered r Y R J z} ≤
      (r.k:ℝ)*(A*(((r.k:ℝ)*(2*R+1)^4)^J*E)) := by
  let I := Finset.range r.k
  let event (k : ℕ) (u : Fin (r.tiles k).n) := {z |
    J ≤ (liveLevels r (neighborhood r R ((r.tiles k).center u)) Y k z).card}
  have sub : {z | ¬ scattered r Y R J z} ⊆ ⋃ k ∈ I, ⋃ u, event k u := by
    intro z hz
    unfold scattered at hz
    push_neg at hz
    obtain ⟨k,hk,u,hu⟩ := hz
    exact Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,Set.mem_iUnion.mpr ⟨u,hu.le⟩⟩
  have cost (k) (hk : k ∈ I) (u) : μ.real (event k u) ≤ ((r.k:ℝ)*(2*R+1)^4)^J*E := by
    have hk' := Finset.mem_range.mp hk
    have count (j) (hj : j < k) :
        ((neighborhood r R ((r.tiles k).center u) j).card:ℝ) ≤ (2*R+1)^4 := by
      have hh := (r.tiles j).overlap (Real.sqrt_pos.mpr (r.pos _))
        (Real.sqrt_le_one.mpr (r.unit _ (hj.trans hk'))) hr ((r.tiles k).center u)
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh
    refine (price_union r _ Y k J hE count (fun v t ht =>
      hp v t (fun j hj => lt_of_le_of_lt (ht j hj) hk'))).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk'.le) (by positivity)) J) hE
  refine (measureReal_mono sub).trans ((measureReal_biUnion_finset_le I _).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => A*(((r.k:ℝ)*(2*R+1)^4)^J*E)) ?_).trans_eq ?_
  · intro j hj
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (fun u _ => cost j hj u)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc _ (Finset.mem_range.mp hj)) (by positivity)
  simp [I]

end Critical.Shield.Method.Cloud
