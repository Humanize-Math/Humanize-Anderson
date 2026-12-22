import Critical.FieldReturn
import Critical.TestRegular
import Critical.FieldMotion

/-! Section 10. Only smooth finite-mode observables are differentiated.
Each reset may use a different heat reference at the shared real law. -/
noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

structure Anchor where
  N : ℝ
  D : ℝ
  ξ : ℝ
  a : ℝ
  b : Record.Band φ W N D ξ a
  observation : b.Observation

namespace Anchor
variable {φ W} (x : Anchor φ W)
def law := x.b.p.law φ W
def back : Return x.law := x.observation.physical

def average (f : Fourier → ℝ) :=
  ∫ z, f z ∂(x.back.damped : Measure Fourier)

def tail (s : ℝ) := approximationCost s (x.ξ*x.N)

end Anchor

structure Arc where
  point : ℝ → Anchor φ W
  scale : ℝ
  large : 1 ≤ scale
  variation : ℝ
  held : ∀ f : Fourier → ℝ, Controlled scale f →
    Secant.Motion (fun t => (point t).average f) variation

namespace Arc
variable {φ W} (p : Arc φ W)

def ε := max ((p.point 0).tail p.scale) ((p.point 1).tail p.scale)

def link : Link (p.point 0).law (p.point 1).law where
  left := (p.point 0).back
  right := (p.point 1).back
  endpoint := p.ε
  variation := p.variation
  held f hf hb hl := by
    obtain ⟨g,hg,ha⟩ := controlled_test p.large f hb hl
    exact ⟨_,(p.held g hg).piece,
      (projection_error (p.point 0).observation hf hb hl hg ha).trans (le_max_left _ _),
      (projection_error (p.point 1).observation hf hb hl hg ha).trans (le_max_right _ _)⟩

def error := (66*kernelCost+4*(p.point 0).D)*Real.exp (-((p.point 0).ξ*(p.point 0).N)/2) +
  (66*kernelCost+4*(p.point 1).D)*Real.exp (-((p.point 1).ξ*(p.point 1).N)/2) +
  2*p.ε+p.variation

theorem error_eq : p.link.error = p.error := rfl
end Arc

def PhysicalMesh (μ ν : Law) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (p : ℕ → Law) (e : ℕ → ℝ), p 0 = μ ∧ p n = ν ∧
    (∀ i < n, ∃ l : Arc φ W, (l.point 0).law = p i ∧ (l.point 1).law = p (i+1) ∧
      l.error ≤ e i) ∧
    3*Real.sqrt (∑ i ∈ Finset.range n, e i) ≤ B

variable {φ W} {μ ν : Law} {B : ℝ}

theorem PhysicalMesh.mesh (h : PhysicalMesh φ W μ ν B) : Mesh μ ν B := by
  obtain ⟨n,p,e,h₀,h₁,ha,hs⟩ := h
  refine ⟨n,p,e,h₀,h₁,?_,hs⟩
  intro i hi
  obtain ⟨l,hl,hr,he⟩ := ha i hi
  rw [← hl,← hr]
  exact ⟨l.link,he⟩

end Critical.RealAxis
