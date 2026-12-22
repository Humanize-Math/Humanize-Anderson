import Critical.TransitArcRawChord

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcRawSolveSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcRawSolveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed


open Shield.Alarm
variable {Y : Ω → ℝ} {K J D₀ E U τ : ℝ} {p : Cover ρ}

variable {e : Modes.Sample Ω} {α : ℕ → ℝ} {Y₀ : ℝ → Modes.Sample Ω}

def Secure.rawState (h : Secure d t a M) (z : Ω) (f : E₀) : UnitTorusDomain :=
  ⟨reaction d t a z f,(h.solve z).1.inDomain f⟩

theorem raw_solve_shift (h : Secure d t a M) (h' : Secure e t a B) (z : Ω)
    (f : E₀) (c : ℝ) :
    let ψ := h.rawState z f
    (c • (reaction e t a z - reaction d t a z)) f =
      -reaction e t a z (c • (e.ref.D ψ - d.ref.D ψ) + (c • (e.V z-d.V z)) (ψ:E₀)) := by
  intro ψ
  let R := reaction e t a z
  have he : e.ref.D ψ + e.V z (ψ:E₀) + screen t a (ψ:E₀) - f =
      e.ref.D ψ - d.ref.D ψ + (e.V z-d.V z) (ψ:E₀) := by
    have hh : d.A z ψ + screen t a (ψ:E₀) = f := (h.solve z).1.apply_inverse f
    rw [d.apply] at hh
    rw [← hh,add_sub_add_right_eq_sub,add_sub_add_comm,ContinuousLinearMap.sub_apply]
  have hs : R (e.ref.D ψ + e.V z (ψ:E₀) + screen t a (ψ:E₀)) = reaction d t a z f := by
    rw [← e.apply]
    exact (h'.solve z).1.inverse_apply ψ
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,← smul_add,← he]
  change c • (R f - reaction d t a z f) = -R (c • _)
  rw [LinearMapClass.map_smul_of_tower,map_sub,hs,← smul_neg,neg_sub]

theorem raw_response (h : Secure (Y₀ r) t a M)
    (hh : ∀ i, Secure (Y₀ (r+α i)) t a M)
    (ht : Tendsto α atTop (𝓝[≠] 0)) {U : UnitTorusDomain → E₀} {D₁ Q₁ : Op}
    (hd : HasDerivAt (fun u => reaction (Y₀ u) t a z) Q₁ r)
    (hk : ∀ f, Tendsto (fun i => (α i)⁻¹ • ((Y₀ (r+α i)).ref.D f -
      (Y₀ r).ref.D f)) atTop (𝓝 (U f)))
    (hv : Tendsto (fun i => (α i)⁻¹ • ((Y₀ (r+α i)).V z -
      (Y₀ r).V z)) atTop (𝓝 D₁)) (f : E₀) :
    let ψ := h.rawState z f
    Q₁ f = -reaction (Y₀ r) t a z (U ψ + D₁ (ψ:E₀)) := by
  intro ψ
  have hc := Shield.Method.Vary.Gauge.raw_curve_chord hd ht
  have hx : Continuous (fun p : Op × E₀ => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hp := (hx.tendsto _).comp (hv.prodMk_nhds (tendsto_const_nhds (x:=(ψ:E₀))))
  have he := ((hx.tendsto _).comp (hc.fst.prodMk_nhds ((hk ψ).add hp))).neg
  have hq := (hx.tendsto _).comp (hc.vel.prodMk_nhds (tendsto_const_nhds (x:=f)))
  exact tendsto_nhds_unique hq (he.congr fun i => (raw_solve_shift h (hh i) z f (α i)⁻¹).symm)

end Critical.LinearFlow.Meter
