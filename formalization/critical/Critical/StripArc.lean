import Critical.StripZone

/-! Openness in the arc topology. Only the incoming face of the
arc can require a separate comparison between microscopic grids. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {a₀ a₁ : ℝ} {f : ℝ → State}

namespace ArcData
variable (d : ArcData W φ m B J R y a₀ a₁ f)

include d

theorem advance (ht : t ∈ Icc a₀ a₁)
    (hz : Zone W φ m B J R y (-t) (f t))
    (hlo : ∀ᶠ u in 𝓝[Icc a₀ a₁] t, Loose β (J/2) (-u) (f u))
    (g : Gauge W φ m B (-a₁)) (hm : Through (g.rolling (-t) (f t)) P y (19/20*R)) :
    ∀ᶠ u in 𝓝[Icc a₀ a₁] t, Zone W φ m B J R y (-u) (f u) := by
  let D := {u ∈ Icc a₀ a₁ | Loose β (J/2) (-u) (f u)}
  have hs : D ⊆ Icc a₀ a₁ := fun _ h => h.1
  have hh := g.rolling_margin (M := fun u => -u) continuousOn_id.neg (d.cont.mono hs)
    (fun _ hu => neg_le_neg hu.1.2) (fun _ hu => d.upper hu.1)
    (fun _ hu => hu.2.safe d.mass) d.radius (show t ∈ D from ⟨ht,hz.1⟩) hm
  have he : 𝓝[Icc a₀ a₁] t ≤ 𝓝[D] t := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    exact inter_mem self_mem_nhdsWithin hlo
  have hleft : ∀ᶠ u in 𝓝[Icc a₀ a₁] t, u = t ∨ a₀ < u := by
    rcases ht.1.eq_or_lt with h|h
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact hu.1.eq_or_lt.imp_left fun he => he.symm.trans h
    exact (Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds h)).mono
      fun _ hu => Or.inr hu
  filter_upwards [hh.filter_mono he,hlo,self_mem_nhdsWithin,hleft] with u hu hl hmem h
  rcases h with rfl|h
  · exact hz
  exact (d.after g ⟨h,hmem.2⟩).mpr ⟨hl,hu⟩

end ArcData

end Critical.Shield.Method.Vary
