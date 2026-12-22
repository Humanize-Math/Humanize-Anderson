import Critical.ConvexField
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Gluing frozen directions. The active velocity at a point is
replaced by a smooth convex combination. A background velocity is
used off a compact neighborhood. Each bump is identically one on the
corresponding member of the finite cover. -/
noncomputable section
namespace Critical.Tangent

open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 650000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x v : E} {B : ℝ}

theorem direction_open (h : Secant.Direction F x v B) :
    ∀ᶠ y in 𝓝 x, Secant.Direction F y v B := by
  have hh : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact hh.eventually (eventually_eventually_nhds.mpr h)

theorem direction_convex (x : E) (F : E → ℝ) (B : ℝ) :
    Convex ℝ {v | Secant.Direction F x v B} := by
  intro u hu v hv a b ha hb ht
  change Secant.Direction F x u B at hu
  change Secant.Direction F x v B at hv
  have hh := (hu.smul ha).add (hv.smul hb)
  rw [← add_mul,ht,one_mul] at hh
  exact hh

variable [FiniteDimensional ℝ E]

private theorem glue {ι : Type*} (U : Set E) (hU : Convex ℝ U)
    (b : E) (hb : b ∈ U) (P : E → Set E) (hP : ∀ x, Convex ℝ (P x))
    (p : ι → E) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (d : ι → E) (hd : ∀ i, d i ∈ U)
    (good : ∀ i, ∀ y ∈ ball (p i) (r i), d i ∈ P y)
    (s : Finset ι) :
    ∃ (g : E → E) (T : Set E), ContDiff ℝ ∞ g ∧ IsCompact T ∧ (∀ y ∉ T, g y = b) ∧
      (∀ y, g y ∈ U) ∧ ∀ y, (∃ i ∈ s, y ∈ ball (p i) (r i/2)) → g y ∈ P y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => b,∅,contDiff_const,isCompact_empty,fun _ _ => rfl,
      fun _ => hb,by simp⟩
  | @insert i s _hi ih =>
    obtain ⟨g,T,hg,hT,hb',hu,h⟩ := ih
    let ψ : ContDiffBump (p i) := ⟨r i/2,r i,half_pos (hr i),half_lt_self (hr i)⟩
    let f (y : E) := ψ y • d i + (1-ψ y) • g y
    have hs : ContDiff ℝ ∞ f :=
      (ψ.contDiff.smul contDiff_const).add ((contDiff_const.sub ψ.contDiff).smul hg)
    have h₀ (y : E) (hy : y ∉ ball (p i) (r i)) : f y = g y := by
      have hh : ψ y = 0 := ψ.zero_of_le_dist (not_lt.mp hy)
      simp [f,hh]
    have h₁ (y : E) (hy : y ∈ ball (p i) (r i/2)) : f y = d i := by
      have hh : ψ y = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall hy)
      simp [f,hh]
    have hj (S : Set E) (hc : Convex ℝ S) (y : E) (hd' : d i ∈ S) (hg' : g y ∈ S) :
        f y ∈ S := hc hd' hg' (ψ.nonneg' y) (sub_nonneg.mpr ψ.le_one)
          (by ring)
    refine ⟨f,T ∪ closedBall (p i) (r i),hs,hT.union (isCompact_closedBall _ _),?_,
      fun y => hj _ hU y (hd i) (hu y),?_⟩
    · intro y hy
      rw [h₀ y (fun he => hy (.inr (ball_subset_closedBall he)))]
      exact hb' _ (fun he => hy (.inl he))
    · rintro y ⟨j,hj',hy⟩
      rcases Finset.mem_insert.mp hj' with rfl | hm
      · rw [h₁ y hy]
        exact good _ y (ball_subset_ball (half_le_self (hr _).le) hy)
      · have hx := h y ⟨j,hm,hy⟩
        by_cases he : y ∈ ball (p i) (r i)
        · exact hj _ (hP y) y (good i y he) hx
        · rwa [h₀ y he]

theorem field {K U : Set E} (hk : IsCompact K) (hU : Convex ℝ U) (b : E) (hb : b ∈ U)
    (A : E → Set E) (ha : ∀ x, Convex ℝ (A x))
    (h : ∀ x ∈ K, ∃ d ∈ U, Secant.Direction F x d B ∧ ∀ᶠ y in 𝓝 x, d ∈ A y) :
    ∃ (g : E → E) (T : Set E), ContDiff ℝ ∞ g ∧ IsCompact T ∧ (∀ y ∉ T, g y = b) ∧
      (∀ y, g y ∈ U) ∧ ∀ y ∈ K, g y ∈ A y ∧ Secant.Direction F y (g y) B := by
  let P (x : E) := A x ∩ {v | Secant.Direction F x v B}
  have hp (x : E) : Convex ℝ (P x) := (ha x).inter (direction_convex x F B)
  have he (x : K) : ∃ d ∈ U, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball (x:E) r, d ∈ P y := by
    obtain ⟨d,hd,h₀,h₁⟩ := h x x.property
    obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (h₁.and (direction_open h₀))
    exact ⟨d,hd,r,hr,fun _ hy => ht hy⟩
  choose d hd r hr ht using he
  let V (i : K) := ball (i:E) (r i/2)
  have hv : K ⊆ ⋃ i, V i := fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (half_pos (hr _))⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover V (fun _ => isOpen_ball) hv
  obtain ⟨g,T,hg,hT,hb',hu,hh⟩ := glue U hU b hb P hp (fun i : K => (i:E)) r hr d hd ht s
  refine ⟨g,T,hg,hT,hb',hu,?_⟩
  intro y hy
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hs hy)
  exact hh y ⟨i,hi,he⟩

end Critical.Tangent
