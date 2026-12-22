import Critical.NodeAffine
import Critical.NodeForward
import Critical.NodeSmall
import Critical.CollarShifted
import Critical.NodeData

/-! Signed difference of the two nodal entries. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed
variable {Z : Type} [MeasurableSpace Z] {p a : ℕ} {φ : UnitTorusMollifier}
  {ε M D δ n w r R₀ h g : ℝ} {z : UnitTorus} {E : Set UnitTorus}
  {hε : 0 < ε} {G : KineticMatrix}
  (l : CutLayer Z p) (x : Cells.Mask p) (i : Fin p) (v ω : Z)
  {c : ℝ} (s : Schedule c) (m j k : ℕ)

def field (s : Schedule c) (m j : ℕ) :=
  (((s.d m)^2:ℝ):ℂ) • addend s m (j+1)

def resolvent (s : Schedule c) (m j k : ℕ) (u : Sample Z) (ω : Z) :=
  reduced (s.d m) (nodes (s.data m) (s.scalar m) u.A (j+1) (k+1) ω)

def signed :=
  observation s m ((l.sample (Function.update x i true)).A) (j+1) (k+1) v -
  observation s m ((l.sample (Function.update x i false)).A) (j+1) (k+1) v

theorem unit (b : Sample Z) (hs : Small s m) :
    |observation s m b.A (j+1) (k+1) ω| ≤ 1 := by
  apply (entry_le (s.data m).unit _).trans
  exact (actual_inverse b ω s m j (k+1) (Nat.succ_pos k)).2.trans
    (inv_le_one_of_one_le₀ (damping_large s m (k+1) hs (Nat.succ_pos k)))

theorem crude (hs : Small s m) : |signed l x i v s m j k| ≤ 2 := by
  refine (abs_sub _ _).trans ?_
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (unit v s m j k _ hs) (unit v s m j k _ hs)

theorem sample_test (d : Response φ hε z r w) (u : ℝ) (y : Z)
    (hy : ∀ b : Bool, let f := l.sample (Function.update x i b)
      Response.Line φ hε z r w f v f y g u) :
    Test (forced l x i v false) (forced l x i v true) ω d.P g (w^2) (damping s m (k+1))
      u (addend s m (j+1)) (s.data m).e |signed l x i y s m j k| := by
  have H (b : Bool) := shifted d (forced l x i v b) ω (l.sample (Function.update x i b))
    y g u s m j (k+1) (Nat.succ_pos k) (hy b)
  refine ⟨_,_,H false,H true,?_⟩
  rw [signed,observation,observation,entry_diff]
  exact Complex.abs_re_le_norm _

end Critical.Collar.Node
