import Critical.CollarUniform
import Critical.CollarShifted

/-! All numerical constraints in a comparison with an unforced
reference. This version allows the two source evaluations to differ
from the reference point. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
structure Ranges (M n w r R : ℝ) (z : UnitTorus) (E : Set UnitTorus) : Prop where
  lower : Real.exp (-3*n) ≤ w
  upper : w ≤ 1
  period : 2*Real.pi*w ≤ 1
  floor : (w^2)⁻¹ ≤ Real.exp (5*n)
  center : n*w ≤ r
  small : r ≤ 1
  shell : 2*Real.pi*R < r
  inner : Metric.closedBall z (16*r) ⊆ E
  outer : E ⊆ Metric.closedBall z (M*n*w)
  meas : MeasurableSet E

structure Rate (a : ℕ) (n δ h g : ℝ) : Prop where
  large : 1 ≤ n
  first : 0 < g
  last : g ≤ 1
  scale : g⁻¹ ≤ n
  pos : 0 < h
  unit : h ≤ 1
  price : h⁻¹ ≤ n^a
  band : h*g*δ⁻¹ ≤ 1/8

open Seed
variable {Z : Type} [MeasurableSpace Z] {p a : ℕ} {φ : UnitTorusMollifier}
  {ε M D δ n w r R h g : ℝ} {z : UnitTorus} {E : Set UnitTorus}
  {hε : 0 < ε} {G : KineticMatrix}
  (l : CutLayer Z p) (x : Cells.Mask p) (i : Fin p) (v ω : Z)

def ExteriorAt (z : UnitTorus) (R : ℝ) :=
  ∀ b : Bool, ∀ f : UnitTorusL2,
    (∀ᵐ u ∂(volume : Measure UnitTorus), dist u z ≤ R → f u = 0) →
      (l.sample (Function.update x i b)).V v f = (l.sample x).V ω f

def RankBound (n : ℝ) :=
  ∀ y, Nonempty (RankCost (nuc (Cube.jump l x i y)) (n^24)
      ‖Cube.jump l x i y‖ (Real.exp (-6*n)))

theorem site (d : Response φ hε z r w) (hc : Uniform M D δ n) (hD : 0 ≤ D)
    (hd : 0 < δ) (h₁ : Ranges M n w r R z E) (h₂ : Rate a n δ h g)
    (ht : l.t/2 = w^2) (hG : matrixCube G (1/8))
    (hv : ∀ b : Bool, Ready hG (l.sample (Function.update x i b)) v w D δ)
    (hw : Ready hG (l.sample x) ω w D δ) (hs : speed w ((l.sample x).A ω))
    (he : ExteriorAt l x i v ω z R) (hr : RankBound l x i n)
    (J : ℝ → ℝ) (s A : ℝ) (ha : threshold D δ n l.t a ≤ A)
    (hj : ∀ u ∈ Set.Ioc (0:ℝ) h, ∃ y : Z, J (s+u) = nuc (Cube.jump l x i y) ∧
      ∀ b : Bool, let f := l.sample (Function.update x i b)
      Response.Line φ hε z r w f v f y g u) :
    Nonempty (Anchor J s h (Seed.weight E A δ l.t (l.sample x) ω)) := by
  have hp := (Real.exp_pos _).trans_le h₁.lower
  have hp' := (mul_pos (zero_lt_one.trans_le h₂.large) hp).trans_le h₁.center
  have hh : Real.exp (-6*n) ≤ w^2 := by
    rw [show -6*n = -3*n + -3*n by ring,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h₁.lower _
  refine on_line d l x i v ω h₂.large hp ht hd hD h₂.pos h₂.first h₂.scale h₂.price
    hh ?_ hr J s A ha hj
  exact hc w h₁.lower h₁.upper h₁.period h₁.floor h₂.first h₂.last h₂.pos h₂.unit h₂.band
    h₁.center h₁.small h₁.shell (forced l x i v false) (forced l x i v true) (l.sample x)
    ω z h₁.meas h₁.outer (d.plateau hp' h₁.small h₁.inner) hG
    (held _ v ω (hv false)) (held _ v ω (hv true)) hw hs
    (same_outside v ω l x _ (he false)) (same_outside v ω l x _ (he true)) l.t ht

end Critical.Collar
