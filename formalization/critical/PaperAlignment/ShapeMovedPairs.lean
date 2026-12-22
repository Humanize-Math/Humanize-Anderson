import PaperAlignment.ShapeMovedRegular
import PaperAlignment.ShapeDriftBeams
import Critical.AnnulusFreeAperturePair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedPairsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedPairsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedPairsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Metric
local instance movedPairsVolume : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


local notation "σ₁" => c₁*Real.log N/(ord:ℝ)
local notation "K₀" => localCap N τ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))
local notation "u₀" => Real.exp (-((historyExponent m+62)*A))
local notation "Q₀" => FreeSum.allowance N τ

variable {D' η G' κ Q J₀ : ℝ}
theorem measured_primitive [NeZero (ord)] (hj : j < endIndex) (v : View (ord) N τ)
    (X : Bloc) (t : UnitTorus) {H₁ : Set (ℕ → Ω)} (hh : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hH : MeasurableSet H₁) (hl : 1 ≤ Real.log N)
    (h : ApertureBounds (ν₀) t (σ₁) η G' κ Q D' (board.cellRate hj t) (board.fullRate hj v t))
    (hp : ∀ i, Bill (ν₀) (fun z =>
      ‖(-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z‖) J₀)
    (hj₀ : 0 ≤ J₀) {ε : ℝ}
    (he : (2*Q*J₀) * decayPrice h.decay + (ord:ℝ)^4 * (3*(Real.sqrt (D'*G'/(η/2))*(G'*J₀))) ≤ ε) :
    let Y := fun i z => (-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z
    Rectangle (ν₀) t (fun i j' z => board.cellScreen hj t H₁ (σ₁) η j' z (Y i z) -
      v.raw t (board.rowTest hj.le z (Y i z)) j') ε := by
  intro Y
  have hn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log N := zero_lt_one.trans_le hl
  have hw : 16*(M*Real.log N)/(ord:ℝ) ≤ (σ₁)/16 := by
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hl,mul_le_mul_of_nonneg_right (le_abs_self M) hx.le]
  simp_rw [←v.rawForm_apply]
  refine h.rectangle (Y:=Y) (r:=OffBall.regions W)
    (fun V => (OffBall.rawInfo W V).le) (board.cellRate_integrable hj t) hh hH ?_
    (fun i => (primitive_inside board hj X t i hw).const_smul ((-normalization A (rₓ) w.2.1.2.1 X)))
    ?_ hj₀ he
  · intro i
    refine ⟨hj₀,(projected_mem board hj X t i).1,?_⟩
    rw [←eLpNorm_norm]
    exact (hp i).bound
  intro k
  filter_upwards [primitive_support board hj X t k hw] with z hz
  intro l
  let c := (-normalization A (rₓ) w.2.1.2.1 X)
  change Supported (c • rowGradient board hj X t k z l) _
  filter_upwards [hz l,Lp.coeFn_smul c (rowGradient board hj X t k z l)] with y hy hy'
  intro h'
  rw [hy',Pi.smul_apply,hy h',smul_zero]


variable {board} {κ Y : ℝ} {t : UnitTorus}
theorem track_pair [NeZero (ord)] (hj : j < endIndex)
    {v : View (ord) N τ} (h : board.TrackRates hj v t g κ)
    (hr : board.RowBudget) (h₁ : Reading.report_bound.choose ≤ N) (hq : Shortage N τ M)
    (hu : τ ≤ 1) (hg : 0 < g) (ha : 1 ≤ g*A)
    (hn : 64 ≤ N) (hl : 100 ≤ Real.log N)
    (hh : 0 ≤ H) (hD : (d₀).rows.D j X ≤ H)
    (hi : Genuine board hj X H t) {H₁ : Set (ℕ → Ω)}
    (hm : MeasurableSet H₁) (he : ∀ᵐ z ∂ν₀, z ∈ H₁) :
    let Y := fun i z => (-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z
    let V := board.cellScreen hj t H₁ (σ₁) ((K₀)/8*g)
    Rectangle (ν₀) t (fun i j' z => V j' z (board.rowBasis hj t i) -
      v.raw t (board.rowTest hj.le z (board.rowBasis hj t i)) j') (g/N^6) ∧
    Rectangle (ν₀) t (fun i j' z => V j' z (Y i z) -
      v.raw t (board.rowTest hj.le z (Y i z)) j') (g*H/N^6/4) := by
  intro Y V
  have hn' := zero_lt_one.trans_le hq.large
  have hu' := h.aperture hj hr h₁ hq hu hg
  have hh' := aperture_rare hn board.fit.low (historyExponent_nonneg m) ha hq.low
    (Nat.cast_nonneg _) (board.fit.order_high hl hj)
  have he' := aperture_rate (Q:=g/N^11) hn hg.le (decayPrice_nn h.positive) h.small le_rfl hh'
  constructor
  · refine board.measured_basis hj v t he hm hq.scale hu' hi.unit ?_
    simp only [mul_one]
    exact he'.trans (div_le_div_of_nonneg_left hg.le (by positivity)
      (pow_le_pow_right₀ hq.large (by decide)))
  have hb : 0 ≤ (d₀).rows.D j X + Sensor.reserve N H/2 :=
    add_nonneg ((d₀).nonnegative X j hj.le).1 (by unfold Sensor.reserve; positivity)
  have hb' : (d₀).rows.D j X + Sensor.reserve N H/2 ≤ 2*H := by
    have hu'' : N^(1/5000:ℝ)*N^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hn']
      exact Real.rpow_le_one_of_one_le_of_nonpos hq.large (by norm_num)
    unfold Sensor.reserve
    linarith only [mul_le_mul_of_nonneg_right hu'' hh,hh,hD]
  have hw := mul_nonneg (zero_le_one.trans hq.low) hb
  have hw' := (mul_le_mul (cap_small hq hu) hb' hb hn'.le).trans_eq
    (by ring : N*(2*H) = 2*N*H)
  refine measured_primitive board hj v X t he hm hq.scale hu' hi.primitive hw ?_
  have h₀' := aperture_scale hn hg.le hh hw hw' he'
  simpa only [mul_assoc] using h₀'

theorem trace_twin [NeZero (ord)] (hj : j < endIndex)
    {G : C₁ → (ℕ → Ω) → (D₀) →L[ℝ] ℝ}
    {t : UnitTorus} (h : TraceFees (s:=(stage)) (j:=j) (N:=N) (θ:=τ) (M:=M) t g κ G)
    (hq : Shortage N τ M)
    (hu : τ ≤ 1) (hl : 100 ≤ Real.log N) (hg : 0 < g) (ht : g ≤ 1)
    (hc : Clearance N τ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hd₀ : g/4 ≤ |board.rowDen hj|) (hR : 0 ≤ ((d₀).rows.D j X + Sensor.reserve N H/2)) (hi : Genuine board hj X H t)
    {H₁ : Set (ℕ → Ω)} (hH : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hy : Even.Bound (ν₀) 256 (fun z => stepDirection board hj X z t) (Real.exp (36*A)*H))
    (i : C₁) :
    eLpNorm (fun z => G i z (stepDirection board hj X z t) -
      Response.focused ν₀ (OffBall.regions W) H₁ t (σ₁) ((K₀)/8*g) G i z (stepDirection board hj X z t)) 128 (ν₀) ≤
      ENNReal.ofReal (2*(g/N^10)*((Q₀)^6*((N^τ)⁻¹*(((d₀).rows.D j X + Sensor.reserve N H/2))/g)) +
        2*(M₀)*(2*(u₀)+(u₀))*(Real.exp (36*A)*H)) := by
  obtain ⟨S,hS,hd,hz,hf,hpair⟩ := h.regular
  have hn := zero_lt_one.trans_le hq.large
  have hc' := zero_lt_one.trans_le hq.low
  have ha := hq.large.trans board.fit.low
  have hu' := cap_small hq hu
  have hl' : 1 ≤ Real.log N := by linarith
  have hv : (σ₁) ≤ (FreeSum.depth N (c₁):ℝ)/(ord:ℝ) :=
    (le_mul_of_one_le_left hc.width.le (show (1:ℝ) ≤ 2 by norm_num)).trans hc.distance
  have hl₀ : 1 ≤ Q₀ := le_trans (by norm_num : (1:ℝ) ≤ 4096) hc.large
  obtain ⟨V,hv₁,hv₂⟩ := cover_sensor (G:=G i) (board.slice_order hj) (board.rowDen hj) i hi.unit hc.width.le
    (board.beams_basis hj t hl') (beams_primitive board hj X t hl') h.positive hq.large hg
    h.small (hf i)
    ((aperture_card hv).trans hk) hl₀ (beams_budget board hj t hl' hi hc hg hR hd₀)
  have he' : (fun z => stepDirection board hj X z t) = whirl (board.slice_order hj)
      (fun i z => ((-normalization A (rₓ) w.2.1.2.1 X))*rowValue board hj X t i z) (board.rowNoise hj t) (board.rowBasis hj t)
      (fun i z => ((-normalization A (rₓ) w.2.1.2.1 X)) • rowGradient board hj X t i z) (board.rowDen hj) :=
    funext fun z => (whirl_scale _ _ _ _ _ _ _ z).symm
  have hm : (K₀)/8*g ≤ M₀ := by
    refine le_trans (mul_le_of_le_one_right (by positivity) ht) ?_
    have hp := historyExponent_nonneg m
    have hu'' := mul_nonneg hp (zero_le_one.trans ha)
    refine le_trans ?_ (Real.add_one_le_exp ((historyExponent m+18)*A))
    linarith only [hu',board.fit.low,ha,hu'']
  have hs : (ν₀).real S ≤ (u₀)^256 := by
    rw [←Real.exp_nat_mul]
    exact hd.trans_eq (by push_cast; congr 1;ring)
  have hi' : Integrable (G i) (ν₀) := Integrable.mono' (integrable_const (M₀))
    (h.measured i).aestronglyMeasurable (Filter.Eventually.of_forall (h.bound i))
  refine twin_price (r:=OffBall.regions W) (x:=tile t i) (R:=(σ₁)/4)
    (OffBall.rawInfo W _).le hi' hS hH (by positivity)
    hm (show 0 ≤ g/N^10 by positivity) (h.bound i)
    (hz i) (hpair i) (by positivity) hs hy hv₁ ?_
  filter_upwards [hv₂] with z h'
  simp only [←he'] at h'
  exact h'


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end