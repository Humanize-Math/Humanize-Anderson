import Critical.FastDropApply
import Critical.AlarmMassSchur

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastDropSlicesSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastDropSlicesOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open ProbabilityTheory
namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r J E : ℝ}

open Shield.Alarm Seed
variable {ρ : ℝ} (p : Cover ρ)

def cut (i : Fin p.n) (U : Op) (y x : E₀) :=
  quadratic U y (slice p i x)

theorem cut_sum (U : Op) (y x : E₀) : ∑ i, cut p i U y x = quadratic U y x := by
  simp only [cut,quadratic,← Complex.re_sum,← inner_sum,← map_sum,slice_sum]

theorem cut_off {i : Fin p.n} {U : Op}
    (h : ∀ x : E₀, Inside x (p.center i) ρ → U x = 0) (y x : E₀) :
    cut p i U y x = 0 := by
  rw [cut,quadratic,h _ (slice_inside p i _),inner_zero_right,Complex.zero_re]

def tile (b f : ℝ → Modes.Sample Ω) (r t : ℝ) (a : Coordinates.Kinetic)
    (i : Fin p.n) (z : Ω) :=
  -((refSum t a 0)^2*cut p i (correction b f z r) (reaction (f r) t a z unitVector)
    (reaction (b r) t a z unitVector))/ρ^2

def tileSecant (b f : ℝ → Modes.Sample Ω) (r t : ℝ) (a L : Coordinates.Kinetic)
    (P Q : Ω → Op) (σ u : ℝ) (i : Fin p.n) (z : Ω) :=
  let U := correction b f z
  let R := reaction (b r) t a z
  let S := reaction (f r) t a z
  show ℝ from -((refSum t a 0)^2*(
    cut p i (U r) (motion (f r) t a L Q σ z unitVector) (R unitVector) +
    cut p i (U r) (S unitVector) (motion (b r) t a L P σ z unitVector) +
    σ⁻¹ * slope (fun v => cut p i (U v) (S unitVector) (R unitVector)) r u))/ρ^2

theorem pair_sum (h : 0 < ρ) (z : Ω) :
    pair b f r t a z = ρ^2 * ∑ i, tile p b f r t a i z := by
  simp only [tile,← Finset.sum_div,mul_div_cancel₀ _ (sq_pos_of_pos h).ne',
    Finset.sum_neg_distrib,← Finset.mul_sum,cut_sum]
  rfl

theorem secant_sum (h : 0 < ρ) (u : ℝ) (z : Ω) :
    secantFee b f r t a L P Q σ u z = ρ^2 * ∑ i, tileSecant p b f r t a L P Q σ u i z := by
  simp only [tileSecant,← Finset.sum_div,mul_div_cancel₀ _ (sq_pos_of_pos h).ne',
    Finset.sum_neg_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    slope_def_module,smul_eq_mul,Finset.sum_sub_distrib,cut_sum]
  rfl

def Clear (b f : ℝ → Modes.Sample Ω) (i : Fin p.n) (z : Ω) (u : ℝ) : Prop :=
  ∀ x : E₀, Inside x (p.center i) ρ → correction b f z u x = 0

theorem tile_off {i : Fin p.n} (h : Clear p b f i z r) : tile p b f r t a i z = 0 := by
  rw [tile,cut_off p h,mul_zero,neg_zero,zero_div]

theorem secant_off {i : Fin p.n} {u : ℝ} (h : Clear p b f i z r) (g : Clear p b f i z u) :
    tileSecant p b f r t a L P Q σ u i z = 0 := by
  simp only [tileSecant,slope_def_module,cut_off p h,cut_off p g,sub_zero,
    smul_zero,mul_zero,add_zero,neg_zero,zero_div]

end Drop
end Critical.LinearFlow.Meter

