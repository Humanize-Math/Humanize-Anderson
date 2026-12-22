import Critical.SpatialRestartPhysical
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartInstallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartInstallSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartInstallBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartInstallVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

theorem window_old (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (K : ℝ)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (family : Alarm.Family m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hd : DecisionJets W φ m B) (hc : RestartCover W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ M θ : ℝ, ∀ n r : ℕ, 2 ≤ θ*r → ∀ᶠ N in atTop,
    ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j}, j < p.J → let H := d.request p z.size x X j
      ∀ {l f o a : ℕ} {u : ℝ}, l ∈ between s N θ j →
      A^f * s.grid.t 0 < s.grid.t (l+1) →
      slotOfferWidth θ n r ≤ f → slotDepth θ n r ≤ f →
      slotOfferPower θ n r ≤ o → o+1 ≤ a → historyExponent m + 61 ≤ u →
      d.WindowTest j l o f n r u H X →
        d.OldWindows j l (j-a) u
          (A^(a+13)*H/scaling w A (Tangent.Radii.radius N A θ 0) X) X := by
  filter_upwards [slot_ready W φ m hB K hL family hT hh hδ hβ hg hd hc] with R hs
  filter_upwards [hs] with J hs
  intro M θ n r hr
  filter_upwards [hs M θ,window_select W φ m B M θ n r hr,spread_coverage W φ m B M hh]
    with N hs hsel hspr A w s d hdec hp hthrough C a b g hg' hq ha hb z p x X j hj H l f o a' u
      hl ht hw hf ho ha' hu htest
  have hd' := matched_bounds g hg' hq ha hb d.fit.low
  have hX : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (13*A)*H := d.trial_request g hg' hq ha hb x hj.le
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hr' := hs d hdec hp hthrough hd'.2.2 g X
  have hA : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hp.1
  refine hspr d hA hd'.2.2 (by unfold slotOfferPower at ho; omega : depth θ ≤ a') hH ?_
  refine hsel d hj hl g ht hw hf ho ha' hu hH hr' ?_ htest
  exact fun _ hi hk => d.nearby_charge g hg' hq x X hj.le hi hk

end Board
end Gauge
end Critical.Shield.Method.Vary
