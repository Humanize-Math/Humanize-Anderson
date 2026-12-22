import Critical.TransitArcPinAllowance
import Critical.SpatialRestartOrbitReady

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitInputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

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
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}

variable {g : Gauge W φ m B M} {Q : (ℕ → Ω) → UnitTorusOperator}

open Tangent.Origin (root)

structure OrbitSite (g : Gauge W φ m B M) (b : ℝ → State) (r l y N σ J R C : ℝ)
    (L : Coordinates.Kinetic) : Prop where
  lower : N ≤ M
  upper : M ≤ 2*N
  start : -M/100 ≤ y
  stop : y ≤ -(2*β)*M
  interior : MeanPath.Interior (g.sample (b r)) P R 0
  safe : Trajectory.Body.Safe β J M (b r)
  free : g.FreeLevel (b r)
  regular : g.Line b r l
  positive : 0 < σ
  unit : ‖L‖ ≤ 1
  mass : cellMassSpeed M N J σ b r
  slope : |σ⁻¹*l| ≤ 800/Real.sqrt N
  small : ‖kinetic (b r)‖ ≤ Meter.radius
  size : ‖kinetic (b r)‖ ≤ root N/N
  terminal : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ)
  scale_le_one : σ ≤ 1

def OrbitSupply (g : Gauge W φ m B M) (y N J R C ξ C₁ α₁ f₀ K₀ A₀ : ℝ) : Prop :=
  ∀ {b : ℝ → State} {r l σ : ℝ} {L : Coordinates.Kinetic},
    g.OrbitSite b r l y N σ J R C L →
    ∀ {a : Coordinates.Kinetic} {Q : (ℕ → Ω) → UnitTorusOperator}
      (h : g.Room (-M,b r,0)), r ∈ Ioo (0:ℝ) 1 →
      (∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024) → ‖a‖ ≤ β/2048 →
      HasDerivAt (fun t => kinetic (b t)) (σ • L) r →
      (∀ᵐ z ∂law₀, HasDerivAt (fun u =>
        Meter.reaction (g.gridPhase (g.grid.firstFace y) (b u)) (τ (-y)) a z) (Q z) r) →
      Meter.KernelReader W Q → Meter.Mark Q →
      Nonempty (Room.OrbitBundle g (g.grid.firstFace y) (b r) (τ (-y)) (kinetic (b r))
        (Meter.moved (g.gridPhase (g.grid.firstFace y) (b r)) (τ (-y)) a Q (kinetic (b r)))
        N ξ σ C₁ α₁) ∧ h.RotatingArc (arcDirection b r l (σ • L)) L y N σ f₀ C₁ K₀ A₀

theorem arc_weight_small (h : Ends β D₀ j p z) (hu : D₀/scale j ≤ 1/128)
    (hb : β ≤ 1) (hn : 0 < N) (hm : scale j ≤ 2*N) (hi : i < k) :
    Meter.arcWeight N j p z k/N ≤ 1 := by
  have hj := scale_pos j
  have hd : |Record.Box.clock j z - Record.Box.clock j p| ≤ (1/100:ℝ)*N := by
    have hh := abs_sub_le (Record.Box.clock j z/scale j) 1 (Record.Box.clock j p/scale j)
    rw [abs_sub_comm 1,← sub_div,abs_div,abs_of_pos hj] at hh
    have hu := (div_le_iff₀ hj).mp (hh.trans (add_le_add h.right h.left))
    linarith only [hu,hm,hn,mul_le_mul_of_nonneg_right hb hj.le]
  have hq := (norm_sub_le z.coordinates p.coordinates).trans
    (add_le_add (h.last.trans hu) (h.first.trans hu))
  have hk : GridLine.part k ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast (show 1 ≤ k by omega))
  unfold Meter.arcWeight Secant.weight
  rw [div_le_iff₀ hn,one_mul]
  exact (mul_le_of_le_one_left (by positivity) hk).trans
    (by linarith only [hd,hn,mul_le_mul_of_nonneg_left hq hn.le])

theorem OrbitSite.small_of_ends (e : Ends β D₀ j p z)
    (hn : 0 < N) (hl : N ≤ scale j) (hD : D₀ ≤ root N)
    (hg : segmentAt k i r ∈ Icc (0:ℝ) 1) :
    ‖kinetic (physicalLine j p z c k i r)‖ ≤ root N/N := by
  refine (e.matrix_close hg).trans ((div_le_div_of_nonneg_right hD (scale_pos j).le).trans ?_)
  exact div_le_div_of_nonneg_left (by unfold Tangent.Origin.root; positivity) hn hl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem ShortTerminal.estimate (h : v.ShortTerminal D₀ R T κ C)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hn : 0 < N) (hl : N ≤ scale j) (hC : 0 ≤ C) :
    v.TerminalPath (physicalLine j p z c k i)
      (C*(Meter.arcWeight N j p z k/N)) := by
  filter_upwards [h.segments e w ht hc hd hi] with t hs ht' e₀ he
  exact (hs ht' e₀ he).mono (mul_le_mul_of_nonneg_left (naturalSize_part hn hl p z k) hC)

end Gauge
end Critical.Shield.Method.Vary

