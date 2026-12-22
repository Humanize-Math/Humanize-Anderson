import Critical.StripVarying
import Critical.StripBody
import Critical.StripTravel

/-! Conversion from local bounds on a frozen field and on the two
types of switches to uniform estimates on the physical matrix and
the measured clock at arbitrary times before exit. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

open Chart Lifts Modes

theorem Body.entries_G (x : Body) : entries (G x) = kinetic x := by
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)
  funext k
  let a := e.symm k
  change G x a.val.1 a.val.2 - (1:KineticMatrix) a.val.1 a.val.2 = x.2.2 k
  rw [G,Matrix.of_apply,add_sub_cancel_left]
  apply congrArg x.2.2
  have he : (⟨(min a.val.1 a.val.2,max a.val.1 a.val.2),min_le_max⟩ : Record.Upper) = a :=
    Subtype.ext (Prod.ext (min_eq_left a.property) (max_eq_right a.property))
  exact (congrArg e he).trans (e.apply_symm_apply k)

namespace StripChain
variable {p : StripChain Body a b} {x : Body} {U : ℕ → ℝ → Prop}
    {K N δ c d D y₀ y₁ : ℝ} {j : ℕ}

def Sampled (p : StripChain Body a b) (x : Body) (U : ℕ → ℝ → Prop)
    (K N δ c d : ℝ) (j : ℕ) (t y₀ y₁ : ℝ) : Prop :=
  ∃ F, p.Varying Body.kinetic x U F K N δ c d ∧ p.seen x F 0 (p.time 0) = y₀ ∧
    p.Refresh Body.kinetic x F (fieldCost K N c) (sensitivity K N δ d) j t y₁

theorem Sampled.track (h : p.Sampled x U K N δ c d j t y₀ y₁)
    (hb : p.Budget Body.kinetic x K N δ c) (hj : j < p.n) (ht : t ∈ p.arc j)
    (hu : p.Until U j t) : (hb.prefix hj ht).Track y₀ y₁ d := by
  obtain ⟨F,hF,rfl,hr⟩ := h
  exact hF.track hb hj ht hu hr

/-- Travel is bounded by the integrated kinetic speed on the same
prefix. Both a frozen measurement and a moving measurement can use
this budget. -/
def Charged (p : StripChain Body a b) (x : Body) (U : ℕ → ℝ → Prop)
    (K N δ c d : ℝ) (j : ℕ) (t y₀ y₁ : ℝ) : Prop :=
  ∀ (hb : p.Budget Body.kinetic x K N δ c) (hj : j < p.n) (ht : t ∈ p.arc j),
    p.Until U j t → (hb.prefix hj ht).travel.Track y₀ y₁ d

theorem Sampled.charged (h : p.Sampled x U K N δ c d j t y₀ y₁)
    (hh : 0 ≤ sensitivity K N δ d) : p.Charged x U K N δ c d j t y₀ y₁ :=
  fun hb hj ht hu => (h.track hb hj ht hu).travel_bound hh

def Observe (p : StripChain Body a b) (x : Body) (U : ℕ → ℝ → Prop)
    (K N δ c : ℝ) (j : ℕ) (t y₀ y₁ : ℝ) : Prop :=
  p.Charged x U K N δ c 1 j t y₀ y₁ ∧
    ∃ G H : KineticMatrix, ∀ l r, l ≤ r →
      |G l r - Body.G x l r| ≤ K/N ∧
      |H l r - Body.G (p.piece x j t) l r| ≤ K/N ∧
      p.Charged x U K N δ c N j t (G l r) (H l r)

theorem Observe.measure (h : p.Observe x U K N δ c j t y₀ y₁)
    (hb : p.Budget Body.kinetic x K N δ c) (hj : j < p.n) (ht : t ∈ p.arc j)
    (hu : p.Until U j t) (hs : SwitchOK K N δ c)
    (hK : 1 ≤ K) (hD : 12*(1+4*K^2) ≤ D) (hn : 1 ≤ N) (hδ : 0 < δ) :
    |y₀-y₁| ≤ D*N^(-δ) ∧ ‖Body.kinetic x-Body.kinetic (p.piece x j t)‖ ≤ D/N := by
  obtain ⟨hy,G,H,hm⟩ := h
  have he : (hb.prefix hj ht).travel.Readings (Body.G x) (Body.G (p.piece x j t)) y₀ y₁ := by
    refine ⟨hy hb hj ht hu,G,H,?_⟩
    intro l r hr
    obtain ⟨h₁,h₂,h₃⟩ := hm l r hr
    exact ⟨h₁,h₂,h₃ hb hj ht hu⟩
  obtain ⟨hc,hg⟩ := he.measure hs hK hD hn hδ le_rfl (by linarith)
  have hh := hg.record.bound
  rw [Body.entries_G,Body.entries_G] at hh
  exact ⟨hc,hh⟩

end StripChain
end Critical.Trajectory
