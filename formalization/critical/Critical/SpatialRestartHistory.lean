import Critical.SpatialRestartUniform

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartHistoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartHistorySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartHistoryBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

variable {r : ℕ} {χ : ℝ}

/-- The only remaining conditional test is taken before the new levels
are inserted. The observable at the target scale retains its true mean. -/
def HistorySlices (j l lo : ℕ) (u a₁ : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x : UnitTorus,
    ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      Allowance W (sensorRadius s l) 128 (d.earlierSlice hk.le hi X x) a₁
        (Real.exp ((u-15)*A)) (Real.exp (-16*A)) (Real.exp (-16*A)/2)

def ActiveEnergies (j : ℕ) (χ : ℝ) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k ≤ endIndex,
    d.NoiseAgrees k ∧ d.EnergyRow hk (Real.exp (rowRate θ χ/4*A))

theorem restart_history (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) (hχ : 0 < χ)
    (hD : r+4 ≤ D) :
    ∀ᶠ A in atTop, ∀ {N C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {j l : ℕ} {J u a₁ : ℝ} {X : TangentV},
      Regime C N θ → d.Register J j l (j-r) D 15 a₁ (Real.exp ((u-15)*A)) X →
      d.ActiveEnergies j χ → d.HistorySlices j l (j-r) u a₁ X →
      d.Restarts j l (j-r) D 15 (strip χ A*a₁) (Real.exp ((u-14)*A)) X := by
  filter_upwards [short_uniform W φ m B M (div_pos (rowRate_pos hχ θ) (by norm_num : (0:ℝ) < 4)),
    channels_ready W φ m B, row_expense hχ θ D, row_upper β M, annularGain_large 128,
    eventual_price D 16, eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius]
      with A hs hc hp hu hn hP hφ hm
  intro N C s w d j l J u a₁ X hr hi ha ht
  have hg := hc d hi.plate.1
  have h : d.Register J j l (j-r) D 16 a₁ (Real.exp ((u-15)*A)) X :=
    ⟨hi.last,hi.slot,hi.plate,hi.length,hi.calibrated,hP,hi.one,hi.two,hi.rows⟩
  refine d.restart_checked h hχ hp (hu d.fit) hn hg ?_
  intro k hk hk' hk₀ x
  obtain ⟨i,hl,hi,hx⟩ := ht k hk hk' hk₀ x
  have hlen : (k:ℝ) ≤ A := (Nat.cast_le.mpr (Nat.le_succ_of_le hk')).trans h.length
  have hw := d.wide_guard hk₀.le hr h.plate hlen hφ hm hD (by omega : k ≤ i+r)
  obtain ⟨hy,hz⟩ := ha k hk hk' hk₀.le
  obtain ⟨E,hE,hf,hb⟩ := hs d hk₀.le hg hy hz
  have he := hb hw X x
  rw [show 4*(rowRate θ χ/4) = rowRate θ χ by ring] at he
  exact ⟨i,hl,hi,E,hE,hf,he,hx⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
