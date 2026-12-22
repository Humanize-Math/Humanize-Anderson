import Critical.AnnulusFreeGradientSource
import Critical.AnnulusFreeGradientControl

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientPointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularGradientPointSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientPointBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum

open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

local notation "π₀" => coord (endLevel+1)
local notation "t₀" => 1/(ord:ℝ)
local notation "i₀" => level s N θ j

variable {κ Y : ℝ}

open Room (HeatedColumn column)

local notation "D₂" => Real.exp (-256*((historyExponent m+63)*A))

local notation "ε₀" => 1/N^12

open Room (ScaledEighth)


variable {d} {t : UnitTorus}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem SensorMoments.jump {n : ℕ} (hj : j ≤ endIndex)
    (h : d.SensorMoments hj n κ) (hp' : d.SensorPrices j n κ)
    (hg : 0 ≤ w.2.1.2.1)
    (hw : w ∈ Plate β J A) (hn : 100 ≤ N) (hφ : 2*φ.radius ≤ Real.exp (Real.log N/100))
    (he : d.gradientGeometry j C) (hκ : 0 < κ) (hG : 0 ≤ gradientSize N θ)
    (hp : Room.columnAllowance q.setup hκ C (gradientSize N θ)
      (gradientSize N θ) ≤ (gradientSize N θ)^3)
    (hpow : w.2.1.2.1*(gradientSize N θ)^3 ≤ A^3) : d.RowSource hj 3 := by
  obtain ⟨S,hS,hμ,hz⟩ := h
  obtain ⟨F,hF,hμf,hf⟩ := hp'
  obtain ⟨hs,hC,b,E,hb,hb',hE,hμ',hthin⟩ := he
  obtain ⟨hu,ht,_⟩ := d.exposure_radius hw hj hn hφ
  have hk : (i₀) ≤ s.grid.k := (s.scheduled d.fit d.small hj).bound
  have hr := d.fit.pos hj
  have ha : (d.site hj).S = (rad j)^2 := d.site_time hj
  have hμf' : (ν₀).real F ≤ D₂ := hμf.trans (Real.exp_le_exp.mpr (by linarith only [s.pos]))
  have hsafe : MeasurableSet ((h₀).safe (i₀)) := by
    rw [← (h₀).frozenSafe_eq hk]
    exact (h₀).frozenSafe_meas hk
  refine ⟨S ∪ F ∪ E ∪ ((h₀).safe (i₀))ᶜ,((hS.union hF).union hE).union hsafe.compl,?_,?_⟩
  · have hD : 5*(D₂) ≤ Real.exp (-256*((historyExponent m+61)*A)) := by
      have hh : 5 ≤ Real.exp (512*A) :=
        le_trans (by linarith only [hn.trans d.fit.low]) (Real.add_one_le_exp _)
      refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
      rw [←Real.exp_add]
      congr 1
      ring
    exact (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add hμ hμf')) hμ')) hs).trans
      ((le_of_eq (by ring)).trans hD))
  filter_upwards [hz,hf,(h₀).jump_bound (endLevel+1) hk] with z h₁ hf h₂
  intro h₃
  have h₄ : z ∈ (h₀).safe (i₀) := Classical.byContradiction fun hc => h₃ (Or.inr hc)
  obtain ⟨h₅,h₆⟩ := h₁ (fun hc => h₃ (Or.inl (Or.inl (Or.inl hc)))) h₄
  have h₉ := hf (fun hc => h₃ (Or.inl (Or.inl (Or.inr hc)))) h₄ h₅
  have h₇ := hthin z (fun hc => h₃ (Or.inl (Or.inr hc)))
  have h₈ := h₂ h₄ (d.site hj) hκ hr hu ha
    (ht.trans (by linarith only [hr])) hb hb' hC hG hG (pow_nonneg hG 3) hp hg h₇ h₉.1 h₆
  refine ⟨(h₀).frozenSafe_good (by rwa [(h₀).frozenSafe_eq hk]),?_⟩
  intro u p
  exact (h₈ u p).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))

end Board
end Gauge
end Critical.Shield.Method.Vary
