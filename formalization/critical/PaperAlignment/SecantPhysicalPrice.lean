import PaperAlignment.SecantDropTotal

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantPhysicalPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

variable {K₀ : ℝ}
variable {hb : β ≤ 1/100000000} {j : ℕ} {σ Z κ W₀ : ℝ} {a U : Coordinates.Kinetic}
    {d : GridDrop.Rates β D₀ Z κ} {P₁ P₂ : Space Ω → UnitTorusOperator}

local notation "line₀" => secantPath p z c k i
local notation "b₀" => (v.chartStage j ∘ line₀)
local notation "b₁" => (v.chartStage (j+1) ∘ line₀)
local notation "s₀" => v.grid.t j
local notation "s₁" => v.grid.t (j+1)
local notation "large₀" => GridDrop.envelope β L
local notation "jump₀" => GridDrop.jump β L

open Meter.Trace.Growth

structure SecantPrices (v : Gauge W φ m B L) (y : ℝ) (p z : State) (c : ℝ → ℝ)
    (k i : ℕ) (r : ℝ) (U : Coordinates.Kinetic) (W₀ K N δ : ℝ) (d : GridDrop.Rates β D₀ Z κ) where
  E : ℕ → ℝ
  profile : let S := v.stripTable y p z c k i r
            ∀ j < S.n, Meter.Trace.Remainder μ₀ (S.d j) (S.t j) (S.t (j+1))
              (S.time j) (S.time (j+1)) (chordAnchor p z k i) U (S.P j) (W₀/N) (E j)
  total : ∑ l ∈ Finset.range (v.grid.firstFace y+1), E l ≤ K/N*N^(-δ)/4
  tiles : v.SecantLocalData y p z c k i r U (W₀/N) d

theorem SecantWindow.prefix_prices (v₀ : v.SecantWindow N J R T A K₀ C H hb)
    (h : v.ZeroMassTrack J R T p z c)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (ho : v.Observation y)
    (hd : DropWindow q B L d) (hk : 6 ≤ K) (hδ : δ ≤ 1)
    (hw : v.SecantPrices y p z c k i r U W₀ K N δ d)
    (hP : let S := v.stripTable y p z c k i r
          ∀ j ≤ S.n, ∀ᵐ x ∂μ₀, HasDerivAt
            (fun u => Meter.reaction ((v.stripTable y p z c k i u).d j) (S.t j) (chordAnchor p z k i) x)
            (S.P j x) r) :
    Nonempty (SecantPrefixProfiles μ₀ (v.stripTable y p z c k i r) (chordAnchor p z k i) U
      W₀ K N δ) := by
  have hn : (v.grid.firstFace y:ℝ) ≤ q.setup.loss.K*L :=
    le_trans (by exact_mod_cast ho.bound : (v.grid.firstFace y : ℝ) ≤ v.grid.k) v.grid.count
  refine ⟨hw.E,fun _ => large₀,fun _ => jump₀,hw.profile,
    v₀.switches h hx hz hi hr ho hd hw.tiles hP,?_⟩
  simpa only [stripTable,Nat.add_sub_cancel] using
    hd.total.bill hn v₀.scale v₀.low hk hδ hw.total

end Gauge
end Critical.Shield.Method.Vary
