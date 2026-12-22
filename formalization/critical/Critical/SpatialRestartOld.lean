import Critical.SpatialRestartPrecise
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartOldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartOldSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartOldBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartOldVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

/-- Old rows are paid by the measured pulse at the preceding slot.
The sole pathwise inputs concern the physical sensor rule and the sparse
activation history. The size of the initial gap is fixed before sampling. -/
theorem pulse_old (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (K : ℝ)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (family : Alarm.Family m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hd : DecisionJets W φ m B) (hc : RestartCover W φ m B K)
    {η : ℝ} (he : historyExponent m+87 ≤ η)
    (hwindow : ∃ C : ℝ, ∀ f n : ℕ, ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A),
      ∃ (ε D κ : ℝ) (l : ℕ), 0 ≤ ε ∧ FrozenWindow s f n 1 K η C ε D κ l) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ M θ : ℝ, ∀ n r : ℕ, 2 ≤ θ*r → ∀ f : ℕ, ∀ᶠ N in atTop,
    ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → d.SensorLine → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j}, j < p.J → let H := d.request p z.size x X j
      ∀ {l a : ℕ} {u c χ : ℝ} {E : Set (ℕ → Ω)},
      let width := f+2+2*(4*n)
      l ∈ between s N θ j →
      A^width * s.grid.t 0 < s.grid.t (l+1) →
      slotOfferWidth θ n r ≤ width → slotDepth θ n r ≤ width →
      restartPower θ n r width + 1 ≤ a → historyExponent m + 61 ≤ u →
      historyExponent m + 60 ≤ c → d.FrozenSurvey (j+1) f n u χ c E →
        d.OldWindows j l (j-a) u
          (A^(a+13)*H/scaling w A (Tangent.Radii.radius N A θ 0) X) X := by
  obtain ⟨C₀,hwindow⟩ := hwindow
  filter_upwards [slot_ready W φ m hB K hL family hT hh hδ hβ hg hd hc] with R hs
  filter_upwards [hs] with J hs
  intro M θ n r hr f
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hwindow (f+2+2*(4*n)) n)
  filter_upwards [hs M θ,window_select W φ m B M θ n r hr,spread_coverage W φ m B M hh,
    eventually_ge_atTop T,eventually_ge_atTop (Room.startFactor B),
    Clearing.precise (K:=K) W φ m B M θ (f+2+2*(4*n)) n r he]
    with N hs hsel hspr hn hm hpay A w s d hdec hline hp hthrough C a b g hg' hq ha hb z p x X j hj H
      l a' u c χ E width hl ht hw hf ha' hu hc' hsur
  have hd' := matched_bounds g hg' hq ha hb d.fit.low
  have hX : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (13*A)*H := d.trial_request g hg' hq ha hb x hj.le
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hr' := hs d hdec hp hthrough hd'.2.2 g X
  have hA : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hp.1
  have ho : slotOfferPower θ n r ≤ restartPower θ n r width := by
    unfold slotOfferPower restartPower
    omega
  have hne : depth θ ≤ slotOfferPower θ n r := by unfold slotOfferPower; omega
  have hlate : slotLag θ n r + depth θ ≤ j := d.slot_late g hj hl (hm.trans d.fit.low) ht hw
  have hwidth : 4*slotLag θ n r ≤ width := by unfold slotOfferWidth at hw; omega
  refine hspr d hA hd'.2.2 (by omega : depth θ ≤ a') hH ?_
  refine hsel d hj hl g ht hw hf ho ha' hu hH hr' ?_ ?_
  · exact fun _ hi hk => d.nearby_charge g hg' hq x X hj.le hi hk
  intro k hk hkj hke y
  obtain ⟨F,hF,hfee,hz,hcloud,hw'⟩ := Clearing.cover hj hkj g hdec hr' hc' hsur
  refine ⟨F,hF,hfee,hz,hcloud,?_⟩
  obtain ⟨ε,D,κ,L,hε,hp'⟩ := hT A (hn.trans d.fit.low) s
  have h₁ (i : ℕ) (hi : i ∈ backWindows θ n r k) :
      d.physicalReadings.D i X ≤ A^(slotLag θ n r+depth θ)*H := by
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
    exact d.nearby_charge g hg' hq x X hj.le (by omega) (by omega)
  exact Clearing.difference_mono
    (hpay d hj hl hkj g (by omega) hwidth hline hdec hε hp' hw' hH hr' h₁ y)
    le_rfl (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show historyExponent m+43 ≤ u-18 by linarith only [hu]) s.pos.le)) le_rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
