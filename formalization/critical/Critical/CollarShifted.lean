import Critical.CollarLine
import Critical.CollarHeld
import Critical.CollarAnchor
import Critical.CollarPolynomial

/-! Combining the analytic and trace-norm estimates at a source
point. The path is sampled only at positive displacements. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed
variable {Z : Type} [MeasurableSpace Z] {p : ℕ}
  {φ : UnitTorusMollifier} {ε r w : ℝ} {z : UnitTorus} {hε : 0 < ε}
  (d : Response φ hε z r w) (l : CutLayer Z p) (x : Cells.Mask p) (i : Fin p)
  (v ω : Z) {g h D δ n : ℝ} {E : Set UnitTorus}

def forced (b : Bool) := hold (l.sample (Function.update x i b)) v

theorem displaced_jump (hg : 0 < g) (hw : 0 < w) (u : ℝ) (y : Z)
    (hy : ∀ b : Bool, let f := l.sample (Function.update x i b)
      Response.Line φ hε z r w f v f y g u) :
    jump (forced l x i v false) (forced l x i v true) ω d.P g (w^2) 1 u =
      Cube.jump l x i y := by
  have he (b : Bool) := d.resolvent (forced l x i v b) ω (l.sample (Function.update x i b)) y g u
    (hy b) hg hw
  exact congrArg₂ (· - ·) (he true) (he false)

def threshold (D δ n t : ℝ) (a : ℕ) :=
  (2*constant D δ+2)*n^(a+74)*t⁻¹*2

theorem on_line {a : ℕ} (hn : 1 ≤ n) (hw : 0 < w) (ht : l.t/2 = w^2) (hd : 0 < δ)
    (hD : 0 ≤ D) (hh : 0 < h) (hg : 0 < g) (hs : g⁻¹ ≤ n) (hh' : h⁻¹ ≤ n^a)
    (he : Real.exp (-6*n) ≤ w^2)
    (hi : h⁻¹*(∫ u in Set.Ioc (0:ℝ) h, ‖jump (forced l x i v false) (forced l x i v true)
      ω d.P g (w^2) 1 u‖) ≤ Seed.weight E (allowanceAt D h n g δ/w^2) δ l.t (l.sample x) ω)
    (hr : ∀ y, Nonempty (RankCost (nuc (Cube.jump l x i y)) (n^24)
      ‖Cube.jump l x i y‖ (Real.exp (-6*n))))
    (J : ℝ → ℝ) (s A : ℝ) (ha : threshold D δ n l.t a ≤ A)
    (hj : ∀ u ∈ Set.Ioc (0:ℝ) h, ∃ y : Z, J (s+u) = nuc (Cube.jump l x i y) ∧
      ∀ b : Bool, let f := l.sample (Function.update x i b)
      Response.Line φ hε z r w f v f y g u) :
    Nonempty (Anchor J s h (Seed.weight E A δ l.t (l.sample x) ω)) := by
  refine anchor (l.sample x) ω J s _
    (continuous_jump _ _ _ _ (sq_pos_of_pos hw) hg zero_lt_one) l.time hh
    (Real.exp_pos (-6*n)).le (show 0 ≤ n^24 from pow_nonneg (zero_le_one.trans hn) _)
    hi ?_ ?_
  · rw [ht]
    refine (pay_le hn hd hD hh hg hs hh' hw he).trans ?_
    rw [show 2*w^2 = l.t by linarith only [ht]]
    exact ha
  · intro u hu
    obtain ⟨y,hy,hy'⟩ := hj u hu
    rw [hy,displaced_jump d l x i v ω hg hw u y hy']
    exact hr y

end Critical.Collar
