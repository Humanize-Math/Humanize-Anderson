import PaperAlignment.ShapeMovedFresh
import PaperAlignment.ShapeMovedSlices
import PaperAlignment.ShapeMovedPaid
import PaperAlignment.ShapeDriftRemote
import Critical.AnnulusFreeRareMature

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedMatureAssemblyOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedMatureAssemblySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedMatureAssemblyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
local instance movedMatureAssemblyVolume : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem capped_exterior [NeZero (ord)] (hj : j < endIndex)
    (hp : GreenSum.Room N τ (GreenSum.roomCost β))
    (hN₀ : 14688 ≤ N) (hbig : 4*N^260 ≤ Real.exp N) (hord : (ord:ℝ) ≤ Real.exp (2*A))
    (hk : View.bufferConstant ≤ N) (hh : 0 ≤ H)
    (ht : τ ≤ 1/100000000) (hP : SamplingBudget β N τ (c₁))
    (hw : (ord:ℝ)*(board.exactView hj hp).w ≤ 2*Real.exp 1*N^τ)
    (hr : RemoteRoot board hj X H)
    (hs : RemoteStep board hj X H) :
    let v := board.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      v.Exterior ((ν₀).restrict ((stageRoom).safe (level (stage) N τ (j+1))))
        (fun z => Move.readRoot board hj.le X z + board.rowTest hj.le z (stepDirection board hj X z t)) (ℓ₀)
        ((Sensor.reserve N H/2)/(2+4*v.envelope)) := by
  intro v
  have hn : 64 ≤ N := by linarith
  have hu := hw
  have hN : 0 < N := by linarith
  have hk' : 1 ≤ N := by linarith
  have hc : (ord:ℝ)*v.w ≤ 8*N^τ := by
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have half : Real.exp ((1:ℝ)/2) ≤ 2 := by
      rw [show (1:ℝ)/2 = -(-(1/2)) by ring,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (by positivity)]
      linarith only [Real.add_one_le_exp (-(1:ℝ)/2)]
    have he := pow_le_pow_left₀ (Real.exp_pos _).le half 2
    rw [sq,←Real.exp_add,add_halves] at he
    linarith only [he]
  have h8 : 8 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hN.le]
    linarith
  have ht' : N^τ ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hk' (by linarith only [ht])
  have hw : (ord:ℝ)*v.w ≤ N :=
    hc.trans ((mul_le_mul h8 ht' (by positivity) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hN.le))

  filter_upwards [hs hp,step_regular board hj X] with t hs' hme
  let V := fun z => Move.readRoot board hj.le X z + board.rowTest hj.le z (stepDirection board hj X z t)
  have hm : StronglyMeasurable V := (readRoot_strong board hj.le X).add hme.1
  have hcost : (Sensor.reserve N H/2)/(2+4*v.envelope) =
      (N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8/2)/(2+4*v.envelope) := by unfold Sensor.reserve; ring
  rw [hcost]
  refine View.exterior_buffer hN₀ board.fit.low board.fit.high hbig hord hk hh
    (v.envelope_limit hn ht hP.price hu) hw ?_
  intro p h
  rw [one_div,inv_order hj] at h ⊢
  have he : Continuous (fun T => (v.kernel T p).re) := by
    unfold View.kernel physicalHeatSmoothedKernel
    fun_prop
  have hm' := (he.comp_stronglyMeasurable hm).aestronglyMeasurable
    (μ:=(ν₀).restrict ((stageRoom).safe (level (stage) N τ (j+1))))
  have h₁ := ((hr hp p h).add (hs' p h) (by decide))
  have h₂ := Capped.bound (f:=fun z => (v.kernel (V z) p).re) (h₁.major (.of_forall fun z => by
    unfold V v
    simp only [View.kernel,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
      inner_add_right,Complex.add_re,le_refl])) hm'
  rw [two_mul]
  simpa only [Nat.cast_ofNat] using h₂.upper

theorem mature_move
    {σ T : ℝ} (hlarge : 4*N^260 ≤ Real.exp N) (hsig : 0 ≤ σ) (hwide : T ≤ N*σ)
    (hT : 0 ≤ T) (hDT : (d₀).rows.D j X ≤ T)
    (hvT : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*T)
    (hhiT : Full board X 256 T (historyExponent m+52))
    (hx : X ≠ 0) (hne : forward (rₓ) w.2.1.2.1 X ≠ 0) (hratio : σ ≤ readingLimit A*‖forward (rₓ) w.2.1.2.1 X‖)
    (hscale : RareVolume N) (hord : (ord:ℝ) ≤ Real.exp (2*A))
    (he : board.Preserved)
    (hreg : Regime C N τ) (hmv : MovingProbes m)
    (hr : Payment board) (hs : board.SafeCost) (hn : 64 ≤ N) (hh : 0 ≤ H)
    (hv : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hq : Shortage N τ M) (hw : normalPrice ≤ FreeSum.allowance N τ)
    (hg : 0 < g) (ha : 1 ≤ g*A) (hu : τ ≤ 1) (hD : (d₀).rows.D j X ≤ H)
    (hfund : board.RowBudget ∧ Shot.transportStart β ≤ A ∧ Real.exp 100 ≤ N) (h₁ : Reading.report_bound.choose ≤ N) (hl : 100 ≤ Real.log N)
    (hM : 1 ≤ M) (ht : g ≤ 1) (hτ : τ ≤ 1/100000000)
    (hp₀ : SamplingBudget β N τ (c₁))
    (hτ₀ : 0 < τ) (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ FreeSum.allowance N τ)
    (hd₀ : ∀ hj : j < endIndex, g/4 ≤ |board.rowDen hj|) (hσ : normal256 ≤ N) (hτ₂ : Turn.stop ≤ N)
    (hhi : Full board X 256 H (historyExponent m+52))
    (hrare : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hj : j < endIndex) (hnear : NearReports board hj X H)
    (htight : TightReports board hj X H) (ho : FreshRows board hj X H)
    (hr₁ : RemoteRoot board hj X H) (hr₂ : RemoteStep board hj X H)
    (hN₀ : 14688 ≤ N) (hbuffer : View.bufferConstant ≤ N)
    (hpat : ∃ v : FreeSum.View (ord) N τ, v.old = (board.site hj.le).S ∧
      ∀ᵐ t ∂(volume : Measure UnitTorus), ∃ κ Y, board.Patterns hj v t g κ Y)
    (hcal : board.Calibrated hj.le) (x : PT) :
    eLpNorm ((restart₀ hj X).moved x) 128 ((d₀).law (j+1)) ≤
      ENNReal.ofReal ((d₀).transport X j g + Sensor.reserve N H) := by
  have hsmall : cellPrice N M ≤ N := by
    refine le_trans (b:=FreeSum.allowance N τ)
      (by linarith only [hq.cash,show 0 ≤ cellPrice N M by unfold cellPrice; positivity]) ?_
    unfold FreeSum.allowance
    exact (Real.rpow_le_rpow_of_exponent_le hq.large
      (by linarith only [hτ] : τ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  have htight₁ := tight_clips board hn board.fit.low hlarge hsig hwide hT hsmall hr hs hhiT hvT hDT hne hratio hj
  have hga := ha.trans (mul_le_mul_of_nonneg_left board.fit.high hg.le)
  obtain ⟨v,hv',hp'⟩ := hpat
  have htr : PointRows board X j g H := by
    intro hp hj'
    letI := board.slice_pos hj'
    have hw₁ : (ord:ℝ)*(board.exactView hj' hp).w ≤ 2*Real.exp 1*N^τ := by
      change (ord:ℝ)*rad (j+1) ≤ 2*Real.exp 1*N^τ
      rw [mul_comm,←div_inv_eq_mul,inv_order hj']
      exact (board.fit.ratio hj').2
    filter_upwards [capped_exterior board hj' hp hN₀ hlarge hord hbuffer hh hτ hp₀ hw₁ hr₁ hr₂,
      hp'] with t hext ht'
    intro H₁ hm he
    obtain ⟨κ,Y,hy'⟩ := ht'
    have hy : board.Patterns hj' (board.exactView hj' hp) t g κ Y := hy'.transpose hv'.symm
    have hgap := gap_budget board hj t hfund.1 hr hs hhi hv hn hq hτ hlarge hrare hM hga hscale hord
      htight hD (htight₁ t) (ho hp t)
    have hf := hfund.1
    have hold : (board.exactView hj' hp).old = (1/(ord:ℝ))^2 := by
      change (board.site hj'.le).S = _
      rw [board.site_time,one_div,inv_order hj']
    have hκ := hy.track hj' hold (board.cellProbe_apply hj' hp t) hf h₁ hq hu hl hg ht hM
    have ha' := track_pair (board:=board) hj' hκ hf h₁ hq hu hg ha hn hl hh hD (genuine board hx hr.retained hs hj' hn hh hv hq hw t) hm he
    have hi := genuine board hx hr.retained hs hj' hn hh hv hq hw t
    have hc := hp₀.kernel.1 (board.slice_order hj')
    have he' := (board.exactView hj' hp).envelope_limit hn hτ hp₀.price hw₁
    have hn' := (board.exactView hj' hp).envelope_nn
    have hg₁ := hy.traces hj' (board.cellProbe_apply hj' hp t) hf h₁ hq hu hg hM
    have hpaid := trace_paid (board:=board) hx hj' hg₁ hq hu hl hg ht hc hk (hd₀ hj') hi
      hm he hv hh hD ha hn hτ₀ hσ hτ₂ (scaled_fee hn hh hn' he') ((stageRoom).safe (level (stage) N τ (j+1)))
    have hfields := point_fields board hj' hp hreg hmv hn hh hM hτ hq hc.large hf hr hhi hv hrare
      hnear ((board.exactView hj' hp).envelope_small hn hτ hp₀.price hw₁) t
    have ht₀ := patterns_localize (board:=board) hx hj' hy hold hf h₁ hq hu hl hg ht hM hc hk (hd₀ hj') hi
      hm he hv hh hD ha hn hτ₀ hσ hτ₂ (half_fee hn hh hn' he') _ hfields
    have htotal (i : C₁) : FreeSum.Bill ((ν₀).restrict ((stageRoom).safe (level (stage) N τ (j+1)))) (fun z =>
        (board.exactView hj' hp).cellMean (M*Real.log N) t (board.rowTest hj'.le z (stepDirection board hj' X z t)) i -
        board.cellScreen hj' t H₁ ((c₁)*Real.log N/(ord:ℝ)) (localCap N τ/8*g) i z (stepDirection board hj' X z t))
        (((Sensor.reserve N H/2)/(2+4*(board.exactView hj' hp).envelope))/8) := by
      simp only [←board.cellProbe_apply hj' hp t]
      exact hpaid i
    exact ⟨ha'.1,ha'.2,hgap.test (fun R => (OffBall.rawInfo W R).le),
      ht₀,htotal,hext⟩
  have hM' := zero_lt_one.trans_le hM
  have hp := ((point_to_measured board hreg hM' hq htr).material hM' hq).projected hmv he (zero_le_one.trans hq.low) hg.le
  have hsave := save_pairs board hj X hτ hq hM hh hnear
  have hproj := cells board hj X hτ hq hM hh hsave htight₁ hmv hreg hfund.1 hn
    (hp₀.kernel.1 (board.slice_order hj)).large hr hs hhi hv hrare (by
      intro hp'
      letI := board.slice_pos hj
      apply (board.exactView hj hp').envelope_small hn hτ hp₀.price
      change (ord:ℝ)*rad (j+1) ≤ 2*Real.exp 1*N^τ
      rw [mul_comm,←div_inv_eq_mul,inv_order hj]
      exact (board.fit.ratio hj).2)
  have hreg' := projected_registered hx hp hproj hreg hr.retained hs hn hh hv hq hw hg hk hτ₀ hτ hD hd₀
    (fun _ => hcal) hfund hp₀
  exact hreg'.moved_actual hp₀ hh hreg hj x

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end