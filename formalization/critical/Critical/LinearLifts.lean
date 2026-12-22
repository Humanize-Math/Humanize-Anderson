import Critical.LinearSides
import Critical.MassSurface

/-!
§§7–8. Select the zero of the clipped terminal mean on each
subinterval of each connecting line. The measurements at the ends
of neighbouring subintervals can use different anchors. There is
no differentiability requirement on the mass at a change of anchor.
-/
noncomputable section
namespace Critical.LinearFlow
open Filter Topology Secant Coordinates Set
open scoped NNReal
set_option maxHeartbeats 480000

/-- On one interval the function b is the clipped terminal mean,
and M gives the measured coordinates as a function of the line
parameter and the mass. Only the values on the unit interval matter. -/
def SectionLift (x z v : Fast) (m : Kinetic) (W K N δ κ : ℝ) : Prop :=
  ∃ (l r : ℝ) (b : ℝ → ℝ → ℝ) (M : ℝ → ℝ → Fast) (h : Mass.Surface b l r),
    (∀ a ∈ Icc l r, Mass.Reaches h.p 0 a →
      ‖M 0 a - x‖ ≤ Real.exp (-(8*κ)*N)/2) ∧
    (∀ a ∈ Icc l r, Mass.Reaches h.p 1 a →
      ‖z - M 1 a‖ ≤ Real.exp (-(8*κ)*N)/2) ∧
    ∀ c : ℝ → ℝ, (∃ L : ℝ≥0, LipschitzWith L c) →
      (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo l r ∧ Mass.Reaches h.p t (c t)) →
      ∃ f : ℝ → Fast, (∀ t ∈ Icc (0:ℝ) 1, f t = M t (c t)) ∧ Tangents f v m W K N δ

variable {K N δ κ : ℝ} {x z v : Fast} {m : Kinetic} {W : ℝ}

theorem SectionLift.select (h : SectionLift x z v m W K N δ κ) :
    ∃ f : ℝ → Fast, Tangents f v m W K N δ ∧
      ‖z - f 1‖ + ‖f 0 - x‖ ≤ Real.exp (-(8*κ)*N) := by
  obtain ⟨l,r,b,M,hb,hx,hz,hm⟩ := h
  obtain ⟨c,hc,he⟩ := hb.lift
  obtain ⟨f,hf,ht⟩ := hm c hc (fun t h => ⟨(he t h).1,(he t h).2.1⟩)
  have hl := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hr := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨h₀,e₀,_⟩ := he _ hl
  obtain ⟨h₁,e₁,_⟩ := he _ hr
  refine ⟨f,ht,?_⟩
  rw [hf _ hr,hf _ hl]
  exact (add_le_add (hz _ (Ioo_subset_Icc_self h₁) e₁)
    (hx _ (Ioo_subset_Icc_self h₀) e₀)).trans_eq (by ring)

def Line (x z : Fast) (m : Kinetic) (y : ℝ) (G : Kinetic) (K N δ κ : ℝ) : Prop :=
  ∃ (k : ℕ) (u : ℕ → Fast) (θ : ℕ → ℝ),
    u 0 = x ∧ u k = z ∧ (k : ℝ) ≤ K*N^5 ∧ (∑ i ∈ Finset.range k, θ i) = 1 ∧
    ∀ i < k, 0 ≤ θ i ∧ SectionLift (u i) (u (i+1)) (θ i • normalize N y G)
      m (θ i * weight N y G) K N δ κ

theorem Line.joined {y : ℝ} {G : Kinetic} (h : Line x z m y G K N δ κ) :
    Joined x z m y G K N δ κ := by
  classical
  obtain ⟨k,u,θ,hx,hz,hn,hs,h⟩ := h
  have hh (i : ℕ) (hi : i < k) := (h i hi).2.select
  choose! f hf using hh
  exact ⟨k,u,f,θ,hx,hz,hn,hs,fun i hi => ⟨(h i hi).1,hf i hi⟩⟩

def Comparison (y y' : ℝ) (G G' : Kinetic) (K N δ κ : ℝ) : Prop :=
  ∃ (x x' z z' : Fast) (m : Kinetic),
    Line x z m y G K N δ κ ∧ Line x' z' m y' G' K N δ κ ∧
    Held x x' K N κ ∧ Held z z' K N κ

theorem Comparison.rectangle (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ j in atTop, ∀ y y' : ℝ, ∀ G G' : Kinetic, Comparison y y' G G' K (scale j) δ κ →
      Rectangle (scale j) (factor K * scale j ^ (-δ)) (2*Real.exp (-(4*κ)*scale j))
        y y' G G' := by
  filter_upwards [Sides.rectangle hK hδ hk] with j hj
  rintro y y' G G' ⟨x,x',z,z',m,h₁,h₂,h₃,h₄⟩
  exact hj y y' G G' ⟨x,x',z,z',m,h₁.joined,h₂.joined,h₃,h₄⟩

end Critical.LinearFlow
