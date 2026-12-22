import Critical.TangentThirdAssembly
import Critical.TangentFourthFlat
import Critical.TangentThirdRates

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3CellsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3CellsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

theorem mode_probe (hw : 0 < w) (b : Seed.Cover w) (i : Fin b.n) (k : I) :
    Probe w (b.center i) (slice b i (e k)) :=
  ⟨slice_inside b i _, Block.slice_mode hw b i k⟩

def slab (U : Ω → Op) (f g : H) (z : Ω) : ℂ := ⟪f,U z g⟫_ℂ

omit [MeasurableSpace Ω] in
theorem decompose (p : Seed.Cover w) (U : Ω → Op) (a b : I) :
    note U a b = tiles (fun i j => slab U (slice p i (e a)) (slice p j (e b))) := by
  ext1 z
  simp only [tiles,Finset.sum_apply,slab,← inner_sum,← map_sum,slice_sum,← sum_inner]
  rfl

def Pieces (P : ProbabilityMeasure Ω) (T : Ω → Tape j) (p : Seed.Cover w)
    (U : Ω → Op) (A L κ : ℝ) :=
  ∀ a b, Grouped P T p (note U a b) A L κ

theorem Local.pieces (h : Local P S (slab U) w E D κ) (p : Seed.Cover w)
    (ha : 0 < A) (he : 0 ≤ E) (hw : 0 < w) (hd : 0 < D)
    (hk : 0 < κ) (hl : 132*D ≤ L) (hb : E * Real.exp (-(κ/264)*L) ≤ A)
    (hq : ∀ {x y f g}, Probe w x f → Probe w y g → Quart P (slab U f g) (w^2*A)) :
    Pieces P S p U A L κ := by
  intro a b
  refine ⟨ha,_,decompose p U a b,?_⟩
  intro i j
  have hx := mode_probe hw p i a
  have hy := mode_probe hw p j b
  exact h.ribbon ha he hw hd hk hl hb hx hy (hq hx hy)

end Residual
end Critical.Trajectory.FirstContact.Outer
