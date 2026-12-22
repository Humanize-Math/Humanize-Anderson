import Critical.TangentBlend
import Critical.FieldMotion

/-! Any transported path may be used. The direction is evaluated at
the moving center. Scaling by the speed of the length coordinate pays
only the length of the piece. -/
noncomputable section
namespace Critical.Tangent
open Filter Set Topology Secant
open scoped ContDiff

set_option maxHeartbeats 550000

variable {F : FieldSpace → ℝ} {K : Set FieldSpace} {B : ℝ}

theorem transport (g : FieldSpace → FieldSpace)
    (hg : ∀ y ∈ K, Direction F y (g y) B)
    (hf : LocallyLipschitz F) (γ : ℝ → FieldSpace) (hγ : LocallyLipschitz γ)
    {L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, γ t ∈ K ∧ HasDerivAt γ (L • g (γ t)) t) :
    Motion (fun t => F (γ t)) (L*B) := by
  refine ⟨hf.comp hγ,?_⟩
  intro t ht
  obtain ⟨hx,hd⟩ := hh t ht
  exact ⟨{
    F := F
    γ := γ
    s := {0}
    v := fun _ => L • g (γ t)
    w := fun _ => 1
    nonneg := fun _ _ => zero_le_one
    total := by simp
    directions := fun _ _ => (hg _ hx).smul hL
    localLip := hf _
    tangent := by simpa using hd
    agree := .rfl }⟩

theorem smooth_transport {U : Set FieldSpace} (hk : IsCompact K) (hU : Convex ℝ U)
    (b : FieldSpace) (hb : b ∈ U) (A : FieldSpace → Set FieldSpace) (ha : ∀ x, Convex ℝ (A x))
    (hf : LocallyLipschitz F)
    (h : ∀ x ∈ K, ∃ d ∈ U, Direction F x d B ∧ ∀ᶠ y in 𝓝 x, d ∈ A y) :
    ∃ (g : FieldSpace → FieldSpace) (T : Set FieldSpace), ContDiff ℝ ∞ g ∧
      IsCompact T ∧ (∀ y ∉ T, g y = b) ∧ (∀ y, g y ∈ U) ∧ (∀ y ∈ K, g y ∈ A y) ∧
      ∀ (γ : ℝ → FieldSpace), LocallyLipschitz γ →
        ∀ {L : ℝ}, 0 ≤ L →
          (∀ t ∈ Ioo (0:ℝ) 1, γ t ∈ K ∧ HasDerivAt γ (L • g (γ t)) t) →
            Piece (fun t => F (γ t)) 0 (L*B) := by
  obtain ⟨g,T,hg,hT,hb',hu,hh⟩ := field hk hU b hb A ha h
  refine ⟨g,T,hg,hT,hb',hu,fun _ hy => (hh _ hy).1,?_⟩
  intro γ hγ L hl ht
  exact (transport g (fun y hy => (hh y hy).2) hf γ hγ hl ht).piece

end Critical.Tangent
