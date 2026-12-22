import PaperAlignment.ShapeChordDerivative
import PaperAlignment.CommonRecenterReading
import Critical.ClockDiagonalWave

/-! The Fourier insertion at a fixed reference matrix. The physical
kinetic matrix may move. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

open Shield.Reset LinearFlow
local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1
local notation "t₀" => RealAxis.HeatSymbol.time (-y)

private theorem secant_symbol (x v : State) (θ : ℝ) (k : Grid 4) :
    matrixSymbol (G (x+θ • v)) k - matrixSymbol (G x) k =
      θ*(matrixSymbol (G v) k - matrixSymbol 1 k) := by
  simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [G,Matrix.of_apply,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem marked_kinetic {v : Input} {θ : ℝ} (h : (F.pinned r₀).Room w) (g : (F.pinned r₁).Room (w+θ • v))
    (j : ℕ) (f : UnitTorusDomain) :
    (g.stage j).ref.D f - (h.stage j).ref.D f = (θ:ℂ) • kineticJet v.2.1 f := by
  rw [g.kinetic_stage,h.kinetic_stage]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_sub,map_smul,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
    matrixKinetic_repr,matrixKinetic_repr,kineticJet_repr,← sub_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_sub,← Complex.ofReal_mul]
  congr 2
  rw [Gauge.Room.data,Gauge.Room.data,(values _ _ g.inside).2.2,(values _ _ h.inside).2.2]
  exact secant_symbol w.2.1 v.2.1 θ k


variable (h : (F.pinned r₀).Room w)
local notation "c₀" => h.contact p.bound p.arc
variable (U : Shield.Reset.Reference (h.contact p.bound p.arc))

def markedMode (k : Grid 4) (z : ℕ → Ω) :=
  Meter.diagonal (e k) (Reference.coefficient (t₀) U.G k) (U.R z)

def markedState (k : Grid 4) (z : ℕ → Ω) : UnitTorusDomain :=
  ⟨U.R z (e k),(U.inverse z).inDomain _⟩

def markedResponse (v : Input) (D : (ℕ → Ω) → Op) (k : Grid 4) (z : ℕ → Ω) :=
  let f := markedState p h U k z
  (-(Reference.coefficient (t₀) U.G k)^2) *
    (⟪kineticJet v.2.1 f + D z (f:UnitTorusL2),(f:UnitTorusL2)⟫_ℂ).re

theorem marked_symmetric (z : ℕ → Ω) : Meter.Symmetric (U.R z) :=
  U.heat.sym_screen (c₀).s (c₀).b U.R U.inverse z

theorem expand (z : ℕ → Ω) (f : UnitTorusDomain) :
    U.operator z f = (h.stage (k₀)).ref.D f +
      (F.pinned r₀).potentialAt (k₀) w z (f:UnitTorusL2) +
      U.heat.L (-y) (f:UnitTorusL2) := by
  rw [h.potential,Reference.operator,RealAxis.HeatSymbol.screened_apply,Sample.apply]
  rfl

theorem mode_step {t : ℝ} (g : (F.pinned r₁).Room (w + t • v))
    (V : Shield.Reset.Reference (g.contact (reroute p r₁).bound (reroute p r₁).arc))
    (hG : V.G = U.G) (ht : t ≠ 0) (k : Grid 4) (z : ℕ → Ω) :
    let f := markedState p h U k z
    let D := t⁻¹ • ((F.pinned r₁).potentialAt (k₀) (w+t • v) z -
      (F.pinned r₀).potentialAt (k₀) w z)
    V.R z (e k + (t:ℂ) • (kineticJet v.2.1 f + D (f:UnitTorusL2))) = (f:UnitTorusL2) := by
  intro f D
  have he : U.operator z f = e k := (U.inverse z).apply_inverse _
  have hL : V.heat = U.heat := by
    unfold Reference.heat
    congr 1 <;> exact hG
  have eq : V.operator z f - U.operator z f =
      (t:ℂ) • (kineticJet v.2.1 f + D (f:UnitTorusL2)) := by
    rw [expand (reroute p r₁) g V,expand p h U,hL,add_sub_add_right_eq_sub,
      add_sub_add_comm,marked_kinetic h g,smul_add]
    congr 1
    change _ = (t:ℂ) • (t⁻¹ •
      (((F.pinned r₁).potentialAt (k₀) (w+t • v) z -
        (F.pinned r₀).potentialAt (k₀) w z) (f:UnitTorusL2)))
    rw [Complex.coe_smul,smul_inv_smul₀ ht,ContinuousLinearMap.sub_apply]
  rw [← eq,← he,add_comm (U.operator z f),sub_add_cancel]
  exact (V.inverse z).inverse_apply f

end ShapeGauges
end Critical.Shield.Method.Vary
end