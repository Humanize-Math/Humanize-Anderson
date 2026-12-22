import Critical.TransitArcScalarFinish
import Critical.TransitArcScalarFlight
import Critical.TransitArcMeanPhysicalBalance
import Critical.TransitArcMeanSpeed
import Critical.MeterExponent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

variable {n : ℕ} {Y F : ℝ → Modes.Sample (ℕ → Ω)}


variable {Q : (ℕ → Ω) → UnitTorusOperator}

local notation "τ" => RealAxis.HeatSymbol.time


local notation "n₀" => g.grid.firstFace y

open Tangent
variable {H b₀ v₀ : ℝ} {w₀ : Fast}
local notation "α₀" => kinetic (b r)
local notation "D₁" => g.gridPhase n₀ (b r)
local notation "U₀" => arcDirection b r l (σ • L)

theorem Room.scalar_budget {p₀ : g.Shot y} {h : g.Room (-M,b r,0)}
    (e : h.CubicBalance p₀ (arcDirection b r l (σ • L)) L σ (N^(-(2*δ))))
    (w : g.ReplayWindow J d)
    (hy : -M ≤ y) (hy' : y ≤ -β*M) (ht : τ (-y) ≤ 1) (hfree : g.FreeLevel (b r))
    (hf : g.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ N) (hn : N ≤ M) (hj : 800 < J)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hσ : 0 < σ) (hL : ‖L‖ ≤ 1)
    (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase n₀ (b u)) (τ (-y)) a z) (Q z) r)
    (hq : Meter.KernelReader W Q) (hδ : δ < 1/200) (hd₀ : 0 ≤ δ)
    (hcost : 1/(β/2) ≤ N)
    (hmean : ∀ i j, |Meter.cosine (Meter.mean law₀ (Meter.ordinary (D₁) (τ (-y)) (α₀))) i j| ≤
      N^(-(2*δ))/2)
    (hj₀ : Meter.Flight N (N*σ) H δ (α₀) L w₀
      (Cubic.Feed.Scalar.base law₀ (h.terminalChannels p₀ (U₀)))
      (Cubic.Feed.Scalar.mark law₀ (h.terminalChannels p₀ (U₀)) σ) b₀ v₀) :
    let V := h.terminalChannels p₀ (U₀)
    let T := Meter.moved (D₁) (τ (-y)) a Q (α₀)
    Meter.ScalarFinish law₀ (D₁) (τ (-y)) (α₀) L T (N*σ) N (Cubic.Feed.Scalar.base law₀ V)
      (Cubic.Feed.Scalar.mark law₀ V σ) (N^(-(2*δ))) (Meter.capacity H) := by
  have he := Ioo_subset_Icc_self hr
  have hi := hf.domain _ he
  have hx := hs _ he
  have hg := (p₀.gap_prefix g hi hx hx).origin
  have hu : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  have h₀ := hu.mono fun u h => (p₀.gap_prefix g (hf.domain u h) (hs u h)
    (ha.trans (by linarith only [q.beta]) : ‖a‖ ≤ β/1024)).origin
  have h₁ := w.terminal_speed p₀ hy ht hf hr hN hj hs ha hσ hL hd hl hm hp
  have h₂ := (hq.move (h.kernelReader p₀.bound hg) hg a).integrable
  have h₃ := w.old_time hy
  have h₄ : N ≤ w.X := by
    have hu : M ≤ Real.exp (2*M) := by linarith only [g.pos,Real.add_one_le_exp (2*M)]
    exact (hn.trans hu).trans ((le_self_pow₀ w.account.one (by decide : (6:ℕ) ≠ 0)).trans w.grow)
  have h₅ : τ (-y)/(β/2) ≤ w.X :=
    (div_le_div_of_nonneg_right ht (half_pos q.beta).le).trans (hcost.trans h₄)
  have heq : τ (-y) = radiusTime y := by rw [RealAxis.HeatSymbol.time,neg_neg]; rfl
  rw [heq] at h₀ hp hg ht h₁ h₂ h₃ h₅ hmean ⊢
  exact h.scalar_finish p₀ hfree.around (hf.arc_direction hd) h₀ hp hg ht hδ hN h₄ w.large h₃ hσ h₅
    (w.raw_price_bound (crudePrice_history m) (hfree.rare p₀ hy' h)) h₂ h₁ e hmean
    (hj₀.last hN hd₀) (hL.trans (hj₀.start.large.trans (Meter.capacity_ge hj₀.start.large)))

end Gauge
end Critical.Shield.Method.Vary
