import Critical.TangentThirdSeparate
import Critical.TangentThirdApart

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3ClusterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3ClusterTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

structure SliceAt (P : ProbabilityMeasure Ω) (T : Ω → Tape j)
    (X : Ω → ℂ) (x v : UnitTorus) (A R t : ℝ) : Prop where
  cost : 0 < A
  moment : Quart P X A
  far : R ≤ dist x v → RMS P X (A*t)
  patch : dist x v ≤ R → ∃ F : Tape j → ℂ, Measurable F ∧ RMS P (X-patched T x R F) (A*t^2)

theorem SliceAt.remote (hx : SliceAt P S X x u A R t) (hy : SliceAt P S Y y v B R t)
    (hz : SliceAt P S Z z k C R t) (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < R)
    (hs : ThreeTape P S D) (hd : D ≤ R) (hu : dist x u ≤ R)
    (hv : dist y v ≤ R) (hk : dist z k ≤ R) (hxy : 32*R ≤ dist x y)
    (hxz : 32*R ≤ dist x z) : ‖τ₃ μ X Y Z‖ ≤ 84*A*B*C*t := by
  obtain ⟨F,hF,h₁⟩ := hx.patch hu
  obtain ⟨G,hG,h₂⟩ := hy.patch hv
  obtain ⟨J,hJ,h₃⟩ := hz.patch hk
  exact hx.moment.apart hy.moment hz.moment hx.cost hy.cost hz.cost ht ht' h₁ h₂ h₃
    (hs hr hd hxy hxz F G J hF hG hJ)

/-- Use the sum of the five edge lengths as the size of the cluster. -/
def reach (x y z u v k : UnitTorus) :=
  dist x u + dist y v + dist z k + dist x y + dist x z

theorem SliceAt.separate (hx : SliceAt P S X x u A R t) (hy : SliceAt P S Y y v B R t)
    (hz : SliceAt P S Z z k C R t) (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < R)
    (hs : ThreeTape P S D) (hd : D ≤ R) (h : 132*R ≤ reach x y z u v k) :
    ‖τ₃ μ X Y Z‖ ≤ 84*A*B*C*t := by
  have ha := hx.cost
  have hb := hy.cost
  have hc := hz.cost
  have hp := mul_pos (mul_pos (mul_pos ha hb) hc) ht
  rcases le_total R (dist x u) with h₁ | h₁
  · exact ((hx.far h₁).triple_bound hy.moment hz.moment).trans (by linarith only [hp])
  rcases le_total R (dist y v) with h₂ | h₂
  · rw [triple_swap]
    exact ((hy.far h₂).triple_bound hx.moment hz.moment).trans (by linarith only [hp])
  rcases le_total R (dist z k) with h₃ | h₃
  · rw [triple_tail,triple_swap]
    exact ((hz.far h₃).triple_bound hx.moment hy.moment).trans (by linarith only [hp])
  unfold reach at h
  have hyx := dist_comm y x
  have hzx := dist_comm z x
  have hzy := dist_comm z y
  by_cases a : 32*R ≤ dist x y
  · by_cases b : 32*R ≤ dist x z
    · exact hx.remote hy hz ht ht' hr hs hd h₁ h₂ h₃ a b
    have d : 32*R ≤ dist y z := by linarith only [h,h₁,h₂,h₃,b,dist_triangle x z y,hzy,hr]
    rw [triple_swap]
    exact (hy.remote hx hz ht ht' hr hs hd h₂ h₁ h₃ (by rwa [hyx]) d).trans_eq (by ring)
  have e : 32*R ≤ dist z x := by linarith only [h,h₁,h₂,h₃,a,hzx,hr]
  have d : 32*R ≤ dist z y := by linarith only [h,h₁,h₂,h₃,a,dist_triangle x y z,hzy,hr]
  rw [triple_tail,triple_swap]
  exact (hz.remote hx hy ht ht' hr hs hd h₃ h₁ h₂ e d).trans_eq (by ring)

end Residual
end Critical.Trajectory.FirstContact.Outer
