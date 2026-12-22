import PaperAlignment.ShapeMovedRegister
import PaperAlignment.ShapeMovedModes
import PaperAlignment.ShapeMovedFringe
import PaperAlignment.ShapeMovedReal
import PaperAlignment.ShapeMovedGenuine
import Critical.AnnulusFreeGround

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedProjectedOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedProjectedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedProjectedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


local instance shapeMovedProjectedVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

open FreeSum
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N

def ProjectedRows (X : Bloc) (j : ℕ) (g H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N τ (GreenSum.roomCost β)) (hj : j < endIndex),
    letI := board.slice_pos hj
    let v := board.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ H₁ : Set (ℕ → Ω), MeasurableSet H₁ → (∀ᵐ z ∂ν₀, z ∈ H₁) →
      ∃ b : Response (ν₀) (Tangent.Radii.order N A τ j) (D₀),
        b.Y = (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z) ∧
        b.primitive = (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z) ∧
        b.basis = board.rowBasis hj t ∧
        ∃ f : Fitted (OffBall.regions W) H₁ t (c₁)
          ((d₀).rows.D j X + Sensor.reserve N H/2) g (board.rowDen hj)
          ((Sensor.reserve N H/2)/(2+4*v.envelope)) (localCap N τ) H (board.slice_order hj)
          v (board.rowNoise hj t) b (readRoot board hj.le X) (board.rowTest hj.le)
          ((stageRoom).safe (level (stage) N τ (j+1))) (board.rowBackground hj.le)
          (rowDirection board hj.le X), f.ℓ = M*Real.log N

def CellProjection (X : Bloc) (j : ℕ) (H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N τ (GreenSum.roomCost β)) (hj : j < endIndex),
    letI := board.slice_pos hj
    let v := board.exactView hj hp
    let R := (d₀).rows.D j X + Sensor.reserve N H/2
    ∀ᵐ t ∂(volume : Measure UnitTorus),
    let hit := FreeSum.Row (OffBall.regions W).completed t (256*(1+|M|)*Real.log N/((Tangent.Radii.order N A τ j):ℝ))
      (FreeSum.allowance N τ*R/8) (n:=(Tangent.Radii.order N A τ j))
    let G := fun i z => (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z
    hit G → ∃ Y : FreeSum.Cell (Tangent.Radii.order N A τ j) → (ℕ → Ω) → ℝ, hit Y ∧
    (∀ i, eLpNorm (fun z => Y i z - G i z) 2 (ν₀) ≤ ENNReal.ofReal ((N^τ)⁻¹*R)) ∧
    (∀ i, Measurable (fun z => v.cellMean (ℓ₀) t (readRoot board hj.le X z) i) →
      FreeSum.Bill (board.pointLaw (j+1)) (fun z => v.cellMean (ℓ₀) t (readRoot board hj.le X z) i - Y i z)
        (((Sensor.reserve N H/2)/(2+4*v.envelope))/8))

variable {board}
theorem projected_registered (hx : X ≠ 0) (hpj : ProjectedRows board X j g H)
    (hcj : CellProjection board X j H)
    (hreg : Regime C N τ) (hr : board.ShapeRetention) (hs : board.SafeCost) (hn : 64 ≤ N) (hh : 0 ≤ H)
    (hv : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hq : Shortage N τ M) (hw : normalPrice ≤ FreeSum.allowance N τ)
    (hg : 0 < g) (hq₀ : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ FreeSum.allowance N τ)
    (ht : 0 < τ) (hu : τ ≤ 1/100000000) (hD : (d₀).rows.D j X ≤ H)
    (hden : ∀ hj : j < endIndex, g/4 ≤ |board.rowDen hj|)
    (hcal : ∀ hj : j < endIndex, board.Calibrated hj.le)
    (hfund : board.RowBudget ∧ Shot.transportStart β ≤ A ∧ Real.exp 100 ≤ N)
    (hp : SamplingBudget β N τ (c₁)) :
    Registered board X j g H (c₁) := by
  intro hc hj x
  letI := board.slice_pos hj
  have hn' := hp.shifted.1
  have hres : 0 ≤ Sensor.reserve N H := by unfold Sensor.reserve; positivity
  have hR := add_nonneg ((d₀).nonnegative X j hj.le).1
    (div_nonneg hres (by norm_num : (0:ℝ) ≤ 2))
  have hw' : (ord:ℝ)*(board.exactView hj hc).w ≤ 2*Real.exp 1*N^τ := by
    change (ord:ℝ)*rad (j+1) ≤ 2*Real.exp 1*N^τ
    rw [mul_comm,←div_inv_eq_mul,inv_order hj]
    exact (board.fit.ratio hj).2
  have he' := (board.exactView hj hc).envelope_limit hn hu hp.price hw'
  filter_upwards [hcj hc hj,hpj hc hj,row_identities board hj X (board.fit.positive.le.trans board.fit.low)] with t hpaid hraw h₀'
  obtain ⟨H₁,hm₁,hh₁,hE₁⟩ := row_collar board hj X t hq.scale
  obtain ⟨b,hY,hT,hB,h₁,hℓ⟩ := hraw H₁ hm₁ hh₁
  have hv₀ := row_screened board hj X t hq.scale b hB hT hm₁ hh₁ hE₁
  have hc' := hp.kernel.1 (board.slice_order hj)
  have hi := genuine board hx hr hs hj hn hh hv hq hw t
  have hsignal := hi.signal.set_price (div_nonneg hi.signal.nn (by norm_num : (0:ℝ) ≤ 8))
    (fun i => (signal_price board hx hr hs hj hn hh hv t i).mono (by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hq.room_eighth hR))
  obtain ⟨Y,hY',hΔ,hcost⟩ := hpaid hsignal
  let h := h₁.data x hv₀ (zero_le_one.trans hq.low) hg hq₀
    hc'.distance hp.price hc'.large hR
    (board.rowBackground_entry hj.le) (rowDirection_entry board hj.le X) (board.rowTest_entry hj.le)
    (by rw [hY]; exact hsignal) Y hY' (by rw [hY]; exact hΔ) (by rw [hℓ]; exact hcost)
    (centeredCurrent_zero board hj.le X hfund.1 hfund.2.1 hfund.2.2)
    (fun k => even_matrix (stageRoom).data.G k) (by
      have hx₀ := readRoot_eq board hj hreg X
      rw [law_next board hj] at hx₀
      filter_upwards [row_real board hj hreg X,hx₀] with z hz hy
      rw [hy]
      exact hz _)
  have hi₀ := h₀' b hY hT
  have hc₀ : Integrable (fun z => board.rowFunctional hj.le z b.constantMode) (ν₀) ∧
      board.rowDen hj = ∫ z, board.rowFunctional hj.le z b.constantMode ∂ν₀ := by
    rw [board.cubic_direction hj t b hB]
    exact board.uniform_integral hj (hcal hj)
  have hc₁ := centeredCurrent_integral board hj.le X hfund.1 hfund.2.1 hfund.2.2
  have he : b.Supplied (OffBall.regions W).completed t N τ (c₁)
      ((d₀).rows.D j X + Sensor.reserve N H/2) (localCap N τ) (board.rowNoise hj t) :=
    ⟨by rw [hY]; exact hi.signal,hi.noise,hi.positive,hi.cost,
      by rw [hB]; exact hi.unit,by rw [hT]; exact hi.primitive⟩
  have hres' : Sensor.reserve N H ≤ H := by
    have hu' : N^(1/5000:ℝ)*N^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hp.price.positive]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn]) (by norm_num)
    unfold Sensor.reserve
    linarith only [mul_le_mul_of_nonneg_right hu' hh,hh]
  have hR' : (d₀).rows.D j X + Sensor.reserve N H/2 ≤ 2*H := by
    linarith only [hres',hD,hh]
  have he'' := scaled_fee hn hh (board.exactView hj hc).envelope_nn he'
  refine ⟨b,hY,hT,hB,⟨(h.readings hi₀ hc₀ hc₁ he hn ht hu hR hR' (hden hj) he'').install (hp.kernel.1 (board.slice_order hj)) hR ?_ ?_⟩⟩
  · exact fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (board.slice_order hj) k y
  · exact fun k y => move_upper (Nat.pos_of_ne_zero (NeZero.ne _)) (board.slice_order hj) k y


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end