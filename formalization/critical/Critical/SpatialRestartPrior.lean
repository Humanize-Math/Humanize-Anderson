import Critical.SpatialRestartUncentered

import Critical.SpatialRestartCenterHigh
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartPriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartPriorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartPriorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

variable {r : ℕ}

theorem old_selected_history (h : d.OldWindows j l (j-r) u (A^(r+13)*H/(σ₀)) X)
    (hr : d.Retention) (hs : d.SafeCost) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hc : (σ₀) ≤ Real.exp (13*A)*H)
    (hd : ∀ i, j-r ≤ i → i ≤ j → (load₀).D i X ≤ A^r * H)
    (hu : historyExponent m+61 ≤ u)
    (hC : rowCost β M N ≤ Real.exp (5*A))
    (hT : (2*(|M*Real.log N|+1))^4 ≤ A^12) :
    d.SelectedHistory j l (j-r) u (A^(r+13)*H/(σ₀)) X := by
  intro k hk hk' hke x
  have hw := h k hk hk' hke x
  have hlo : j-r ≤ k := by
    obtain ⟨_,_,_,_,hz⟩ := hw
    obtain ⟨_,_,ha,hb,_⟩ := hz.exists
    exact ha.trans hb
  refine d.old_selected hw
    (d.oldMean_probe hke.le X hr hs hh hv hc (hd k hlo hk') hT x)
    ((d.oldMean_high hke.le X hr hC x).trans ?_)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have he : 2 ≤ Real.exp A := by linarith only [s.large,Real.add_one_le_exp A]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hu s.pos.le]

open Alarm.OffBall

/-- Only the earlier path and its force difference are tested. The
centering of each physical reading is accounted for by its old charge. -/
def PriorSlices (hj : j < endIndex) (X : TangentV) (r D f n : ℕ) (u H χ : ℝ)
    (E : Set (ℕ → Ω)) :=
  forward (r₀) w.2.1.2.1 X ≠ 0 →
    ∀ l ∈ between s N θ j, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
    let a₁ := A^(r+13)*H/scaling w A (r₀) X
    d.OldWindows j l (j-r) u a₁ X ∧
    d.EarlierRows hj X l f n (j-r) D (strip χ A*a₁) (Real.exp ((u-14)*A)) χ E


theorem prior_adaptive (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hh : 103 < m.H)
    (hβ : β ≤ 1/100000000) (h₃ : OffBall.Clipping W φ (crudePrice m+2) (B/2))
    (J R M θ : ℝ) :
    ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), ∀ {u₀ : ℕ}, ActiveCenter W φ m B J R N u₀ w →
      ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) → w ∈ Plate β J A →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)} {u χ : ℝ} {r D f n : ℕ}, historyExponent m+61 ≤ u →
        d.PriorSlices hj X r D f n u H χ E → d.AdaptiveSlices hj X r D f n u H χ E := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((row_upper β M).and (cube_price M))
  filter_upwards [eventually_ge_atTop T,Shot.calibration_safe W φ m J R hβ h₃,
    retention W φ m B hh] with N hL hsafe hret
  intro hv A s w d u₀ hA hB' hN' hP C a b' h' hg' hq h₄ hb' z p x X j hj H E u χ r D f n
    hu hst hx l hl hy
  obtain ⟨hC,hT'⟩ := hT A (hL.trans d.fit.low)
  obtain ⟨hhist,hrows⟩ := hst hx l hl hy
  refine ⟨?_,hrows⟩
  have hs : d.SafeCost := fun _ hi => hsafe hv hA hB' hN' d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  have hlA : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hw' : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds h' hg' hq h₄ hb' d.fit.low).2.2
  have hX : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (13*A)*H := d.trial_request h' hg' hq h₄ hb' x hj.le

  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hσ := (balancing_norm s.pos.le hx).trans hX
  exact d.old_selected_history hhist (hret d hlA hw') hs hH hX hσ
    (fun _ hi hk => d.nearby_charge h' hg' hq x X hj.le hi hk) hu (hC d.fit) (hT' d.fit).2.1


end Board
end Gauge
end Critical.Shield.Method.Vary
