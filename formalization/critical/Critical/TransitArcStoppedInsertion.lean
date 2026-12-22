import Critical.TransitArcStoppedTable
import Critical.FastDropPair
import Critical.FastCurveCosts

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω}

open Compare
variable {K ε : ℝ} {w y : Fast} {J C : ℝ}

open ProbabilityTheory
variable {b : ℝ → Modes.Sample Ω} {r : ℝ} {Q : Ω → Op}

theorem Insertion.same (he : Q =ᵐ[μ] P) (ha : 0 < A) (hb : 0 < B)
    (h₁ : variance (ordinary d t a 0) μ ≤ A^2) (h₂ : variance (observed d t a L P σ) μ ≤ A^2) :
    Insertion μ d d t a L P Q σ A B := by
  refine ⟨ha,hb,h₁,h₂,?_,?_⟩
  · rw [sub_self,variance_zero]
    exact sq_nonneg _
  have hv : (0 : Ω → ℝ) =ᵐ[μ] observed d t a L Q σ - observed d t a L P σ := by
    filter_upwards [he] with z hz
    simp only [Pi.zero_apply,Pi.sub_apply,observed,motion,hz,sub_self]
  have h := (IdentDistrib.of_ae_eq (aemeasurable_const (b:=(0:ℝ))) hv).variance_eq
  change variance 0 μ = _ at h
  rw [← h,variance_zero]
  exact sq_nonneg _

theorem Regular.pulse_transport [IsProbabilityMeasure μ] (g : Regular b s a M J C) (h : Regular b t a H W N) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
      pulse b t a r =ᵐ[μ] changeScreen (b r) s t a (pulse b s a r) := by
  filter_upwards [g.derivative (μ:=μ),h.derivative (μ:=μ)] with r hg hh hr
  have hw : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  filter_upwards [hg hr,hh hr] with z hz hz'
  exact hz'.unique (Drop.transfer (hw.mono fun u hu => (g.safe _ hu).origin)
    (hw.mono fun u hu => (h.safe _ hu).origin) hz)

end Critical.LinearFlow.Meter
