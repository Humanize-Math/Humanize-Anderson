import PaperAlignment.MassLocal
import PaperAlignment.TargetChoice

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance massLocalChoiceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P

open Trajectory.Chart (entries)
variable {M D : KineticMatrix} {c g Q : ℝ} {i : Cutoff}


open Method.Vary.Gauge
variable {θ R : ℝ}


def LocalMasses (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ θ ∈ Ico (0:ℝ) 1, ∀ᶠ R in atTop, ∀ᶠ L in atTop,
    ∀ v : Gauge W φ m B L, ∃ f : State → ℝ,
      LocallyLipschitzOn (massDomain β L R θ) f ∧
      ∀ z ∈ massDomain β L R θ, ∀ d : ℝ,
        v.MassChoice R (massArgument z) z.1 d ↔ d = f z

theorem local_masses (h : PrescribeMass W φ m B) (hb : β ≤ 1) :
    LocalMasses W φ m B := by
  intro θ hθ
  filter_upwards [h θ hθ,eventually_gt_atTop (0:ℝ)] with R ⟨E,hE,hf⟩ hR
  filter_upwards [hf,eventually_gt_atTop (0:ℝ)] with L hL hp v
  obtain ⟨f,hf,hs,_⟩ := hL v
  refine ⟨fun z => f z.1 (massArgument z),?_,?_⟩
  · have hn : L ∈ Icc (⌊L⌋₊:ℝ) (⌊L⌋₊+1) :=
      ⟨Nat.floor_le hp.le,(Nat.lt_floor_add_one L).le⟩
    refine mass_local (k:=⌊L⌋₊) ?_ hb hp hR hE
    intro p hp z hz
    obtain ⟨h₁,h₂⟩ := within_mass hp
    obtain ⟨h₃,h₄⟩ := within_mass hz
    have hh := hs _ _ h₁ h₃ _ hn _ _ h₂ h₄
    obtain ⟨hp₀,hp₁,_,hp₂⟩ := argument_eq p hp.1
    obtain ⟨hz₀,hz₁,_,hz₂⟩ := argument_eq z hz.1
    rw [hp₀,hp₁,hp₂,hz₀,hz₁,hz₂] at hh
    exact hh
  intro z hz d
  obtain ⟨hc,ha⟩ := within_mass hz
  obtain ⟨hy,hu⟩ := hf _ hc _ ha
  exact ⟨hu d,fun hd => hd.symm ▸ hy⟩

#print axioms local_masses
end Critical.Shield.Prescribed
