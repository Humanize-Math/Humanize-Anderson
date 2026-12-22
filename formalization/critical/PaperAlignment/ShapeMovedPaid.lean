import PaperAlignment.ShapeMovedPairs
import Critical.AnnulusFreeTwinPaidPoints

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedPaidOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedPaidSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedPaidBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Metric
local instance movedPaidVolume : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


local notation "σ₁" => c₁*Real.log N/(ord:ℝ)
local notation "K₀" => localCap N τ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))
local notation "u₀" => Real.exp (-((historyExponent m+62)*A))
local notation "Q₀" => FreeSum.allowance N τ

variable {board} {κ Y : ℝ}
theorem trace_paid (hx : X ≠ 0) [NeZero (ord)] (hj : j < endIndex)
    {G : C₁ → (ℕ → Ω) → (D₀) →L[ℝ] ℝ}
    {t : UnitTorus} (h : TraceFees (s:=(stage)) (j:=j) (N:=N) (θ:=τ) (M:=M) t g κ G)
    (hq : Shortage N τ M)
    (hu : τ ≤ 1) (hl : 100 ≤ Real.log N) (hg : 0 < g) (ht : g ≤ 1)
    (hc : Clearance N τ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ FreeSum.allowance N τ)
    (hd₀ : g/4 ≤ |board.rowDen hj|) (hi : Genuine board hj X H t)
    {H₁ : Set (ℕ → Ω)} (hM₁ : MeasurableSet H₁) (hH : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hv : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hh : 0 ≤ H) (hD : (d₀).rows.D j X ≤ H)
    (hga : 1 ≤ g*A) (hn : 64 ≤ N) (hs : 0 < τ)
    (hσ : normal256 ≤ N) (hτ : Turn.stop ≤ N) {ε : ℝ}
    (hε : 153*H/N^5 ≤ ε) (S : Set (ℕ → Ω)) (i : C₁) :
    FreeSum.Bill ((ν₀).restrict S) (fun z =>
      G i z (stepDirection board hj X z t) -
        Response.focused ν₀ (OffBall.regions W) H₁ t (σ₁) ((K₀)/8*g) G i z (stepDirection board hj X z t)) (ε/8) := by
  have hN := zero_lt_one.trans_le hq.large
  have hres : 0 ≤ Sensor.reserve N H := by unfold Sensor.reserve; positivity
  have hD₁ := ((d₀).nonnegative X j hj.le).1
  have hR : 0 ≤ (d₀).rows.D j X + Sensor.reserve N H/2 := by positivity
  have hres' : Sensor.reserve N H ≤ H := by
    have hu' : N^(1/5000:ℝ)*N^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hN]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn]) (by norm_num)
    unfold Sensor.reserve
    linarith only [mul_le_mul_of_nonneg_right hu' hh,hh]
  have hR' : (d₀).rows.D j X + Sensor.reserve N H/2 ≤ 2*H := by
    linarith only [hres',hD,hh]
  have hy := step_256 board hx hj t hn hl hh hv hg hga hd₀ hσ hτ
  have hh' : 0 ≤ ε := (show 0 ≤ 153*H/N^5 by positivity).trans hε
  have hsig := trace_twin (board:=board) hj (G:=G) h hq hu hl hg ht hc hk hd₀ hR hi hH hy i
  have hm := step_measured board hj X t
  have hi' : StronglyMeasurable (Response.focused ν₀ (OffBall.regions W) H₁ t (σ₁) ((K₀)/8*g) G i) :=
    aperture_local hM₁ (OffBall.rawInfo W _).le
  refine ⟨by positivity, (beam_link (h.measured i) hm).sub (beam_link hi' hm), ?_⟩
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (hsig.trans (ENNReal.ofReal_le_ofReal (twin_loss hn board.fit.low hs hg hR hR' hh hε)))

theorem patterns_localize (hx : X ≠ 0) [NeZero (ord)] (hj : j < endIndex)
    {v : View (ord) N τ} {t : UnitTorus} (h : board.Patterns hj v t g κ Y)
    (hold : v.old = (1/(ord:ℝ))^2)
    (hr : board.RowBudget) (h₁ : Reading.report_bound.choose ≤ N) (hq : Shortage N τ M)
    (hu : τ ≤ 1) (hl : 100 ≤ Real.log N) (hg : 0 < g) (ht : g ≤ 1) (hM : 1 ≤ M)
    (hc : Clearance N τ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ FreeSum.allowance N τ)
    (hd₀ : g/4 ≤ |board.rowDen hj|) (hi : Genuine board hj X H t)
    {H₁ : Set (ℕ → Ω)} (hM₁ : MeasurableSet H₁) (hH : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hv : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hh : 0 ≤ H) (hD : (d₀).rows.D j X ≤ H)
    (hga : 1 ≤ g*A) (hn : 64 ≤ N) (hs : 0 < τ)
    (hσ : normal256 ≤ N) (hτ : Turn.stop ≤ N)
    {ε : ℝ} (hε : 153*H/N^5 ≤ ε/2) (S : Set (ℕ → Ω))
    {F : (ℕ → Ω) → Op} (hf : Fields (OffBall.regions W) t (σ₁) (FreeSum.allowance N τ*((d₀).rows.D j X + Sensor.reserve N H/2)/8)
      S v (M*Real.log N) ε F) :
    (0 < ε → PointChecks (OffBall.regions W) t (σ₁)
      (FreeSum.allowance N τ*((d₀).rows.D j X + Sensor.reserve N H/2)/8)
      H₁ S v (M*Real.log N) ((K₀)/8*g) ε
      F (fun z => board.rowTest hj.le z (stepDirection board hj X z t))
      (fun z => stepDirection board hj X z t)) ∧
    (ε ≤ 0 → LocalSamples (OffBall.regions W) t (σ₁)
      (FreeSum.allowance N τ*((d₀).rows.D j X + Sensor.reserve N H/2)/8)
      H₁ S v (M*Real.log N) ((K₀)/8*g) ε
      F (fun z => board.rowTest hj.le z (stepDirection board hj X z t))
      (fun z => stepDirection board hj X z t)) := by
  have hp := hf.lift (U:=fun z => board.rowTest hj.le z (stepDirection board hj X z t))
    (H₀:=H₁) (Y:=fun z => stepDirection board hj X z t) (c:=(K₀)/8*g) (by
      intro p hp
      have hq' := h.points hj hold hr h₁ hq hu hg hM hp
      exact ⟨_,trace_paid (board:=board) hx hj hq' hq hu hl hg ht hc hk hd₀ hi hM₁ hH hv hh hD hga hn hs hσ hτ hε S⟩)
  refine ⟨fun _ => hp,?_⟩
  intro he
  have hN := zero_lt_one.trans_le hq.large
  have hh' : H = 0 := by
    have hu' := (div_le_iff₀ (show 0 < N^5 by positivity)).mp (hε.trans (by linarith : ε/2 ≤ 0))
    rw [zero_mul] at hu'
    linarith only [hu',hh]
  have hD₁ := ((d₀).nonnegative X j hj.le).1
  have hz : (fun z => stepDirection board hj X z t) =ᵐ[ν₀] 0 := by
    have hy := step_256 board hx hj t hn hl hh hv hg hga hd₀ hσ hτ
    refine (eLpNorm_eq_zero_iff hy.measured (show (↑(256:ℕ) : ℝ≥0∞) ≠ 0 by norm_num)).mp ?_
    exact le_antisymm (hy.upper.trans_eq (by simp only [hh',mul_zero,ENNReal.ofReal_zero])) bot_le
  have hres : Sensor.reserve N H = 0 := by simp [Sensor.reserve,hh']
  have hn' : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  exact hp.dormant hn' (mul_pos (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hq.scale))
    (by rw [hres,le_antisymm (hD.trans_eq hh') hD₁]; simp)
    (by have hu' : 0 ≤ ε/2 := (by positivity : 0 ≤ 153*H/N^5).trans hε; linarith)
    hM₁ (step_measured board hj X t) hz (fun V => (OffBall.rawInfo W V).le)


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
