import Critical.SpatialRestartOrder

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartSelectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartSelectSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartSelectBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "crude" => Real.exp ((historyExponent m+21)*A)
local notation "small" => Real.exp (-42*A)
local notation "ε₀" => Real.exp (-16*A)
variable {G : ℝ} {r : ℕ} {χ : ℝ}

/-- The older block may vary with the environment and the observation.
The same deterministic ball majorant and the same error work for all
selected alternatives. No measurability of a selection is assumed. -/
def Selected (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ) (x : UnitTorus) (ρ a₁ a₂ : ℝ) :=
  ∃ (F : Pieces.Tape → ℝ) (Q : (ℕ → Ω) → ℝ),
    RawMajor W ρ 128 F a₁ a₂ (ε₀) ∧ Bound ν₀ 128 Q ((ε₀)/2) ∧
    ∀ᵐ z ∂ν₀, ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      ‖d.earlierSlice hk hi X x z‖ ≤ ‖F (Pieces.project W z)‖ + ‖Q z‖

theorem selected_const {hk : k ≤ endIndex} {x : UnitTorus} (h : lo ≤ i) (hi : i ≤ k)
    (b : Allowance W ρ 128 (d.earlierSlice hk hi X x) a₁ a₂ (ε₀) ((ε₀)/2)) :
    d.Selected hk X lo x ρ a₁ a₂ := by
  obtain ⟨F,Q,hF,hQ,hh⟩ := b
  exact ⟨F,Q,hF,hQ,hh.mono fun _ hz => ⟨i,h,hi,hz⟩⟩

theorem selected_local (hk : k < endIndex)
    (x : UnitTorus) (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude)) (hg : 0 ≤ G)
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)))
    (b : d.ShortResponse hk.le X lo D x E G (small))
    (h : d.Selected hk.le X lo x (R₀) a₁ a₂) :
    d.LocalMotion hk.le X l lo D 16 a₁ a₂ G (d.normalizedRow hk X x) := by
  obtain ⟨F,Q,hF,hQ,hh⟩ := h
  let U z := ‖F (Pieces.project W z)‖ + ‖Q z‖ + d.hiddenBatch hk.le X lo E z
  refine ⟨U,_,?_,⟨d.hit_list hk.le X (le_refl lo) D x⟩,?_⟩
  · have hb := hQ.norm.add (d.hiddenBatch_bound hk.le X lo hn hm he) (by decide)
    rw [add_halves] at hb
    unfold Bill
    simp only [one_mul]
    refine ⟨F,_,hF,hb,.of_forall fun z => ?_⟩
    unfold U
    rw [add_assoc]
    exact (norm_add_le _ _).trans (add_le_add (norm_norm _).le le_rfl)
  filter_upwards [d.row_alternatives hk x hu hg b,hh] with z hz hz'
  obtain ⟨i,hi,hℓ,hq⟩ := hz'
  exact (hz i hi hℓ).trans (add_le_add ((add_le_add hq le_rfl).trans (Real.le_norm_self _)) le_rfl)

def SelectedHistory (j l lo : ℕ) (u a₁ : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x : UnitTorus,
    d.Selected hk.le X lo x (sensorRadius s l) a₁ (Real.exp ((u-15)*A))

theorem restart_selected (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) (hχ : 0 < χ)
    (hD : r+4 ≤ D) :
    ∀ᶠ A in atTop, ∀ {N C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {j l : ℕ} {J u a₁ : ℝ} {X : TangentV},
      Regime C N θ → d.Register J j l (j-r) D 15 a₁ (Real.exp ((u-15)*A)) X →
      d.ActiveEnergies j χ → d.SelectedHistory j l (j-r) u a₁ X →
      d.Restarts j l (j-r) D 15 (strip χ A*a₁) (Real.exp ((u-14)*A)) X := by
  filter_upwards [short_uniform W φ m B M (div_pos (rowRate_pos hχ θ) (by norm_num : (0:ℝ) < 4)),
    channels_ready W φ m B, row_expense hχ θ D, row_upper β M, annularGain_large 128,
    eventual_price D 16, eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius]
      with A hs hc hp hu hn hP hφ hm
  intro N C s w d j l J u a₁ X hr hi ha ht
  have hg := hc d hi.plate.1
  have h : d.Register J j l (j-r) D 16 a₁ (Real.exp ((u-15)*A)) X :=
    ⟨hi.last,hi.slot,hi.plate,hi.length,hi.calibrated,hP,hi.one,hi.two,hi.rows⟩
  refine d.row_restart hχ h ?_ hp
  intro k hk hk' hk₀ x
  have hx := ht k hk hk' hk₀ x
  have hlen : (k:ℝ) ≤ A := (Nat.cast_le.mpr (Nat.le_succ_of_le hk')).trans h.length
  have hw := d.wide_guard hk₀.le hr h.plate hlen hφ hm hD (by omega : k ≤ (j-r)+r)
  obtain ⟨hy,hz⟩ := ha k hk hk' hk₀.le
  obtain ⟨E,hE,hf,hb⟩ := hs d hk₀.le hg hy hz
  have he := hb hw X x
  rw [show 4*(rowRate θ χ/4) = rowRate θ χ by ring] at he
  exact d.selected_local hk₀ x (d.shortLine_crude hk₀.le (hu d.fit) hg x)
    (Real.exp_pos _).le hn hE hf he hx

end Board
end Gauge
end Critical.Shield.Method.Vary
