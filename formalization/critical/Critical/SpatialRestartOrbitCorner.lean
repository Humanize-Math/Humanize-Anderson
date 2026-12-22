import Critical.SpatialRestartOrbitEndpoint

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitCornerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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


variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {C₁ α₁ β₀ C₂ : ℝ}

namespace Room

local notation "Y₀" => Meter.moved (D₁) (τ (-y)) a Q (α₀)

omit [Nonempty Ω] in
theorem OrbitBundle.point {p₀ : g.Shot y}
    (d₁ : OrbitBundle g n₀ (b r) (τ (-y)) (α₀) (Y₀) N ξ σ C₁ α₁)
    (e : d₁.home.CubicBalance p₀ (U₀) L σ (N^(-(2*δ))))
    (w : g.ReplayWindow J d)
    (hy : -M ≤ y) (hy' : y < -β*M) (ht : τ (-y) ≤ 1) (hfree : g.FreeLevel (b r))
    (hf : g.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ N) (hn : N ≤ M) (hj : 800 < J)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hσ : 0 < σ) (hL : ‖L‖ ≤ 1)
    (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase n₀ (b u)) (τ (-y)) a z) (Q z) r)
    (hq : Meter.KernelReader W Q) (hδ : δ < 1/200) (hd₀ : 0 ≤ δ)
    (hcost : 1/(β/2) ≤ N)
    (hx : Trajectory.Body.Safe β J M (b r))
    (hi : MeanPath.Interior (g.sample (b r)) P R 0)
    (hn' : M ≤ 2*N) (hy₁ : -M+Real.log 32/2 ≤ y)
    (hξ : 0 < ξ) (hπ : 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1) (hq' : Meter.Mark Q)
    (hu : SpanColumns W φ m B J R ξ N C₁ α₁) (hready : MotionReady W φ m B ξ C₁ α₁ N)
    (_hwin : SourceWindow g)
    (he : Meter.MeanWindow (β/2) heatCost ξ δ C₁ α₁ N)
    (href : Meter.ReferenceWindow (β/2) heatCost β₀ N) (hk : α₁ ≤ β₀) (hc : 1 ≤ C₁)
    (hpin : PinAllowance β (N^ξ)) (hshape : ShapeAllowance β (N^ξ))
    (hmar : Meter.Margin β D₀ H N δ ξ) (hct : Meter.Control D₀ C₂)
    (hK : Meter.capacity H ≤ K/2) (hK' : C₂*(1+Meter.capacity H) ≤ K/2)
    (hj₀ : Meter.Flight N (N*σ) H δ (α₀) L w₀
      (Cubic.Feed.Scalar.base law₀ (d₁.home.terminalChannels p₀ (U₀)))
      (Cubic.Feed.Scalar.mark law₀ (d₁.home.terminalChannels p₀ (U₀)) σ) b₀ v₀) :
    ∃ (x : Coordinates.Kinetic) (M' : ℝ), ‖(0:Coordinates.Kinetic)-x‖ ≤ 2*N^(-(1/2:ℝ)) ∧
      Meter.Safe (D₁) (τ (-y)) x M' ∧
      Meter.Cumulants law₀ D₀ N (N*σ) ξ (τ (-y)) x (D₁)
        (Meter.moved (D₁) (τ (-y)) a Q x) ∧
      AtAnchor (N • Meter.tangent (Meter.reading law₀ N (τ (-y)) (D₁) x)
        (Meter.measuredShift law₀ N (τ (-y)) a (D₁) Q x)) w₀ (N*σ) (K/2) N (N^(-δ)) := by
  have hh := hs _ (Ioo_subset_Icc_self hr)
  have hg := p₀.gap_prefix g hx.toInside hh hh
  have ha' := p₀.gap_prefix g hx.toInside hh (ha.trans (by linarith only [q.beta]) : ‖a‖ ≤ β/1024)
  have hY := hq.move (d₁.home.kernelReader p₀.bound hg.origin) hg.origin a
  have hmark := ha'.origin.transport_reference hg.origin hq'
  have hstart : -M ≤ y := by linarith only [hy₁,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 32)]
  obtain ⟨hmn,hbd⟩ := d₁.endpoint p₀ (hh.trans (by linarith only [q.short])) hg ht hπ hn hN hσ
    hξ he hY hmark href hk hc hready hstart hy'
    (fun ha => hu g hn hn' hx hh hi p₀ hy₁ hy' ha d₁.ht) hpin hshape
  have hfin := scalar_budget e w hy hy'.le ht hfree hf hr hN hn hj hs ha hσ hL hd hl hm hp hq
    hδ hd₀ hcost hmn hj₀
  have hn₀ := zero_lt_one.trans_le hN
  have hsmall : ‖kinetic (b r)‖ ≤ 2*N^(-(1/2:ℝ)) := by
    refine hx.small.trans ?_
    rw [Real.rpow_neg hn₀.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
    exact div_le_div₀ (by norm_num) (by norm_num) (Real.sqrt_pos.mpr hn₀) (Real.sqrt_le_sqrt hn)
  refine ⟨kinetic (b r),_,by rw [zero_sub,norm_neg]; exact hsmall,hg,?_⟩
  refine hmar.point hj₀ hN (mul_pos hn₀ hσ) hd₀ hsmall hg hmark hfin ?_ hct hK hK'
  rw [mul_div_cancel_left₀ _ hn₀.ne']
  exact hbd

end Room
end Gauge
end Critical.Shield.Method.Vary
